import Majorants
namespace G2436
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL
open ATG.BinaryPVProof ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVCut
open ATG.NativeBisectionCode2428 G2428
noncomputable section

theorem eval_subst {n m} (r : Fin n → Term m) (t : Term n) (x : Args m) :
 evalTerm (substTerm r t) x=evalTerm t (fun j=>evalTerm (r j) x) := by
 have h:=value_subst standardStructure r t x
 simp only [standard_value] at h
 rw [h]
 congr 1
 funext j
 exact standard_value (r j) x

def liftTerm {n} (t : Term n) : Term (n+1) := substTerm (fun j => .var j.succ) t

theorem lift_exact {n} (t : Term n) (x : Args n) (v : Nat) :
 evalTerm (liftTerm t) (push v x)=evalTerm t x := by
 rw [liftTerm,eval_subst]
 rfl

def divTerm {n} (a b : Term n) : Term n :=
 chooseT b (.app (witness divTest) ![succ a,a,b]) z

def subTerm {n} (a b : Term n) : Term n :=
 chooseT (leT b a) (.app (witness subTest) ![succ a,a,b]) z

def modTerm {n} (a b : Term n) : Term n :=
 subTerm a (mul (divTerm a b) b)

theorem divTerm_exact {n} (a b : Term n) (x : Args n) :
 evalTerm (divTerm a b) x = evalTerm a x / evalTerm b x := by
 unfold divTerm chooseT
 change evalCode chooseCode (fun j=>evalTerm (![b,.app (witness divTest) ![succ a,a,b],z] j) x)=_
 rw [eval_vec3,choose_exact]
 change (if evalTerm b x=0 then 0 else
    evalCode (witness divTest) (fun j=>evalTerm (![succ a,a,b] j) x))=_
 rw [eval_vec3]
 by_cases h:evalTerm b x=0
 · simp [h]
 · rw [if_neg h]
   change evalCode (witness divTest) (push (evalTerm a x+1) ![evalTerm a x,evalTerm b x])=_
   exact div_witness_exact _ _ (Nat.pos_of_ne_zero h)

theorem subTerm_exact {n} (a b : Term n) (x : Args n) :
 evalTerm (subTerm a b) x = evalTerm a x - evalTerm b x := by
 unfold subTerm chooseT
 change evalCode chooseCode (fun j=>evalTerm (![leT b a,.app (witness subTest) ![succ a,a,b],z] j) x)=_
 rw [eval_vec3,choose_exact]
 change (if evalCode leCode (fun j=>evalTerm (![b,a] j) x)=0 then 0 else
    evalCode (witness subTest) (fun j=>evalTerm (![succ a,a,b] j) x))=_
 rw [eval_vec2,le_exact,eval_vec3]
 by_cases h:evalTerm b x≤evalTerm a x
 · simp only [h,if_true,one_ne_zero,if_false]
   change evalCode (witness subTest) (push (evalTerm a x+1) ![evalTerm a x,evalTerm b x])=_
   exact sub_witness_exact _ _ h
 · simp [h,Nat.sub_eq_zero_of_le (by omega : evalTerm a x≤evalTerm b x)]

theorem modTerm_exact {n} (a b : Term n) (x : Args n) :
 evalTerm (modTerm a b) x = evalTerm a x % evalTerm b x := by
 rw [modTerm,subTerm_exact]
 change evalTerm a x-evalTerm (divTerm a b) x*evalTerm b x=_
 rw [divTerm_exact,Nat.mod_eq_sub_mul_div,Nat.mul_comm]

def minTerm {n} (a b : Term n) : Term n:=chooseT (leT a b) a b

theorem minTerm_exact {n} (a b : Term n) (x : Args n) :
 evalTerm (minTerm a b) x=min (evalTerm a x) (evalTerm b x) := by
 unfold minTerm chooseT
 change evalCode chooseCode (fun j=>evalTerm (![leT a b,a,b] j) x)=_
 rw [eval_vec3,choose_exact]
 change (if evalCode leCode (fun j=>evalTerm (![a,b] j) x)=0 then evalTerm b x else evalTerm a x)=_
 rw [eval_vec2,le_exact]
 by_cases h:evalTerm a x≤evalTerm b x
 · simp [h]
 · simp [h,Nat.min_eq_right (by omega : evalTerm b x≤evalTerm a x)]

def prefixTerm {n} (t i : Term n) : Term n:=ms t (subTerm (len t) i)

theorem prefixTerm_exact {n} (t i : Term n) (x : Args n) :
 evalTerm (prefixTerm t i) x=G2420.pref (evalTerm t x) (evalTerm i x) := by
 unfold prefixTerm
 change evalCode .msp (fun j=>evalTerm (![t,subTerm (len t) i] j) x)=_
 rw [eval_vec2]
 change evalTerm t x / 2^evalTerm (subTerm (len t) i) x=_
 rw [subTerm_exact]
 change evalTerm t x / 2^((evalTerm t x).size-evalTerm i x)=_
 rw [size_bits]
 rfl

def digitTerm {n} (B p i clock : Term n) : Term n :=
 modTerm (divTerm p (powTerm B (prefixTerm clock i))) B

theorem digitTerm_exact {n} (B p i clock : Term n) (x : Args n)
 (h : evalTerm i x≤G2420.bits (evalTerm clock x)) :
 evalTerm (digitTerm B p i clock) x=G2420.digit (evalTerm B x) (evalTerm p x) (evalTerm i x) := by
 rw [digitTerm,modTerm_exact,divTerm_exact,powTerm_exact,prefixTerm_exact,ATG.AdviceNative2431.prefix_paid_length _ _ h]
 rfl

#print axioms eval_subst
#print axioms divTerm_exact
#print axioms subTerm_exact
#print axioms modTerm_exact
#print axioms minTerm_exact
#print axioms digitTerm_exact
end
end G2436
