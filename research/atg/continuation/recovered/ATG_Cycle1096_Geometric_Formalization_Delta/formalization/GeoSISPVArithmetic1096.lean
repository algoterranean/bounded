import BinaryPVBisectionWitness1071
import GeoSISVerifier1096
import Mathlib.Tactic.FinCases

/-! Actual intrinsic binary-PV formed code for bounded-digit arithmetic.
    Bisection runs one step per input bit via the existing checked witness
    code; no arbitrary arithmetic-function constructor is introduced. -/
namespace ATG.GeoSISPVArithmetic1096
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.BinaryPVNamedPower ATG.BinaryPVBisectionWitness1071
open ATG.BinaryPVOpenInduction ATG.BinaryPVSharpSearch1071
open ATG.BinaryPVCNCompiler (boolNum boolNum_if boolNum_le boolNum_true boolNum_false)
open ATG.GeoSISVerifier1096 ATG.GeoSISPack1095
noncomputable section
set_option maxHeartbeats 2000000

def subTest : Code 3 := .compose (leT (add (.var 0) (.var 2)) (.var 1))

def subT {n : Nat} (a b : Term n) : Term n :=
  chooseT (leT b a) (.app (witness subTest) ![succ a,a,b]) z

def subCode : Code 2 := .compose (subT (.var 0) (.var 1))

theorem subTest_exact (t a b : Nat) :
    evalCode subTest (push t ![a,b]) = if t+b≤a then 1 else 0 := by
  change evalCode leCode (fun j=>evalTerm (![add (.var 0) (.var 2),.var 1] j) (push t ![a,b]))=_
  rw [eval_vec2]
  exact le_exact _ _

theorem subWitness_exact (a b : Nat) (h : b≤a) :
    evalCode (witness subTest) (push (a+1) ![a,b]) = a-b := by
  let t := evalCode (witness subTest) (push (a+1) ![a,b])
  have h0 : evalCode subTest (push 0 ![a,b])≠0 := by rw [subTest_exact]; simp [h]
  have he : evalCode subTest (push (a+1) ![a,b])=0 := by
    rw [subTest_exact, if_neg (by omega)]
  have hw := witness_spec subTest (a+1) ![a,b] h0 he
  change t+1≤a+1 ∧ evalCode subTest (push t ![a,b])≠0 ∧
    evalCode subTest (push (t+1) ![a,b])=0 at hw
  rw [subTest_exact,subTest_exact] at hw
  have ht : t+b≤a := by by_contra! h'; simp [h'] at hw
  have ht' : ¬t+1+b≤a := by intro ht'; simp [ht'] at hw
  omega

theorem sub_exact (a b : Nat) : evalCode subCode ![a,b]=a-b := by
  unfold subCode subT chooseT
  change evalCode chooseCode (fun i=>evalTerm (![leT (.var 1) (.var 0),
    .app (witness subTest) ![succ (.var 0), .var 0,.var 1],z] i) ![a,b])=_
  rw [eval_vec3]
  have hle : evalTerm (leT (.var 1) (.var 0)) ![a,b] = evalCode leCode ![b,a] := by
    change evalCode leCode (fun j=>evalTerm (![.var 1,.var 0] j) ![a,b])=_
    rw [eval_vec2]
    rfl
  have hw : evalTerm (.app (witness subTest) ![succ (.var 0), .var 0,.var 1]) ![a,b] =
      evalCode (witness subTest) ![a+1,a,b] := by
    change evalCode (witness subTest) (fun j=>evalTerm (![succ (.var 0), .var 0,.var 1] j) ![a,b])=_
    rw [eval_vec3]
    rfl
  rw [hle,hw]
  change evalCode chooseCode ![evalCode leCode ![b,a],evalCode (witness subTest) ![a+1,a,b],0]=_
  rw [choose_exact,le_exact]
  by_cases h:b≤a
  · rw [if_pos h]
    change evalCode (witness subTest) ![a+1,a,b]=a-b
    have he : (![a+1,a,b] : Args 3)=push (a+1) ![a,b] := by funext j; fin_cases j <;> rfl
    rw [he,subWitness_exact a b h]
  · rw [if_neg h]
    simp [Nat.sub_eq_zero_of_le (by omega : a≤b)]

def divTest : Code 3 := .compose (leT (mul (.var 0) (.var 2)) (.var 1))

def divT {n:Nat} (a q : Term n) : Term n :=
  chooseT q (.app (witness divTest) ![succ a,a,q]) z

def divCode : Code 2 := .compose (divT (.var 0) (.var 1))

theorem divTest_exact (t a q : Nat) :
    evalCode divTest (push t ![a,q]) = if t*q≤a then 1 else 0 := by
  change evalCode leCode (fun j=>evalTerm (![mul (.var 0) (.var 2),.var 1] j) (push t ![a,q]))=_
  rw [eval_vec2]
  exact le_exact _ _

theorem divWitness_exact (a q : Nat) (hq : 0<q) :
    evalCode (witness divTest) (push (a+1) ![a,q]) = a/q := by
  let t := evalCode (witness divTest) (push (a+1) ![a,q])
  have h0 : evalCode divTest (push 0 ![a,q])≠0 := by rw [divTest_exact]; simp
  have hmul : a+1≤(a+1)*q := by
    simpa using Nat.mul_le_mul_left (a+1) (show 1≤q by omega)
  have he : evalCode divTest (push (a+1) ![a,q])=0 := by
    rw [divTest_exact, if_neg (by omega)]
  have hw := witness_spec divTest (a+1) ![a,q] h0 he
  change t+1≤a+1 ∧ evalCode divTest (push t ![a,q])≠0 ∧
    evalCode divTest (push (t+1) ![a,q])=0 at hw
  rw [divTest_exact,divTest_exact] at hw
  have ht : t*q≤a := by by_contra! h'; simp [h'] at hw
  have ht' : a<(t+1)*q := by by_contra! h'; simp [h'] at hw
  have hl : t≤a/q := (Nat.le_div_iff_mul_le hq).2 ht
  have hu : a/q<t+1 := (Nat.div_lt_iff_lt_mul hq).2 ht'
  omega

theorem div_exact (a q : Nat) : evalCode divCode ![a,q]=a/q := by
  unfold divCode divT chooseT
  change evalCode chooseCode (fun i=>evalTerm (![.var 1,
    .app (witness divTest) ![succ (.var 0), .var 0,.var 1],z] i) ![a,q])=_
  rw [eval_vec3]
  have hw : evalTerm (.app (witness divTest) ![succ (.var 0), .var 0,.var 1]) ![a,q] =
      evalCode (witness divTest) ![a+1,a,q] := by
    change evalCode (witness divTest) (fun j=>evalTerm (![succ (.var 0), .var 0,.var 1] j) ![a,q])=_
    rw [eval_vec3]
    rfl
  rw [hw]
  change evalCode chooseCode ![q,evalCode (witness divTest) ![a+1,a,q],0]=_
  rw [choose_exact]
  by_cases h:q=0
  · simp [h]
  · rw [if_neg h]
    have he : (![a+1,a,q] : Args 3)=push (a+1) ![a,q] := by funext j; fin_cases j <;> rfl
    rw [he,divWitness_exact a q (by omega)]

def modT {n:Nat} (a q : Term n) : Term n :=
  .app subCode ![a,mul q (.app divCode ![a,q])]

def modCode : Code 2 := .compose (modT (.var 0) (.var 1))

theorem modTerm_exact {n : Nat} (a q : Term n) (x : Args n) :
    evalTerm (modT a q) x = evalTerm a x % evalTerm q x := by
  unfold modT
  change evalCode subCode (fun j=>evalTerm (![a,mul q (.app divCode ![a,q])] j) x)=_
  rw [eval_vec2,sub_exact]
  change evalTerm a x - evalTerm q x *
    evalCode divCode (fun j=>evalTerm (![a,q] j) x)=_
  rw [eval_vec2,div_exact]
  have h := Nat.mod_add_div (evalTerm a x) (evalTerm q x)
  omega

theorem mod_exact (a q : Nat) : evalCode modCode ![a,q]=a%q :=
  modTerm_exact (.var 0) (.var 1) ![a,q]

/-- Physical digit access to a fixed-width row-major residue matrix, using
    only the already formed length, msp, smash, add, multiply and modulus. -/
def cellTerm {k:Nat} (q cols a r i : Term k) : Term k :=
  modT (ms a (mul (len q) (add (mul r cols) i))) (sh q one)

def cellCode : Code 5 := .compose (cellTerm (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

theorem size_eq_bitlen (q : Nat) (hq : q≠0) : q.size=bitlen q := by
  apply Nat.le_antisymm
  · exact Nat.size_le.mpr (q_lt_base q hq)
  · have he := (size_bound_exact q q.size).2 (Nat.lt_size_self q)
    simpa [sizeNat,hq] using he

theorem cell_exact (q cols a r i : Nat) (hq : q≠0) :
    evalCode cellCode ![q,cols,a,r,i] = readCell q cols a r i := by
  change evalTerm (cellTerm (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) ![q,cols,a,r,i]=_
  unfold cellTerm
  rw [modTerm_exact]
  change (a/2^(q.size*(r*cols+i)))%2^(q.size*Nat.size 1)=_
  rw [Nat.size_one,Nat.mul_one,size_eq_bitlen q hq]
  rfl

theorem sizeNat_eq_size (q : Nat) : sizeNat q = q.size := by
  by_cases h : q=0
  · subst q; simp [sizeNat,Nat.size_zero]
  · simp [sizeNat,h,size_eq_bitlen q h]

/-- Actual open syntax of the marked dense input guard; all comparisons
    compiled by the existing intrinsic open-formula compiler. -/
def headerFormula : OpenFormula 4 :=
  .and (.le (succ two) (.var 0))
    (.and (.le one (.var 1))
      (.and (.le (succ (mul (.var 1) (len (.var 0)))) (.var 2))
        (.eq (len (.var 3)) (succ (mul (mul (.var 1) (.var 2)) (len (.var 0)))))))

def headerCode : Code 4 := .compose (testOpen headerFormula)

theorem headerFormula_exact (q n m a : Nat) :
    standardEval ![q,n,m,a] headerFormula ↔ inputHeaderOK q n m a=true := by
  change (3≤q ∧ 1≤n ∧ n*q.size+1≤m ∧ a.size=n*m*q.size+1) ↔ _
  simp only [inputHeaderOK,decide_eq_true_eq,mapInputWidth,inputPayloadLength,sizeNat_eq_size]
  constructor
  · rintro ⟨hq,hn,hm,ha⟩
    rw [size_eq_bitlen q (by omega)] at hm ha
    exact ⟨hq,hn,hm,ha⟩
  · rintro ⟨hq,hn,hm,ha⟩
    rw [size_eq_bitlen q (by omega)]
    exact ⟨hq,hn,hm,ha⟩

theorem headerCode_exact (q n m a : Nat) :
    evalCode headerCode ![q,n,m,a]=1 ↔ inputHeaderOK q n m a=true := by
  change evalTerm (testOpen headerFormula) ![q,n,m,a]=1 ↔ _
  rw [testOpen_exact,boolNum_if]
  by_cases h:standardEval ![q,n,m,a] headerFormula <;> simp [h,←headerFormula_exact]

#print axioms headerCode_exact
#print axioms sub_exact
#print axioms div_exact
#print axioms mod_exact
#print axioms cell_exact
end
end ATG.GeoSISPVArithmetic1096
