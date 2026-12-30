import BinaryPVGrammarBits
import BinaryPVIteration
import BinaryPVCompare
namespace D2690
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVGrammarBits ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVSelect
noncomputable section
set_option maxHeartbeats 2000000
-- Same literal low-bit formed recursion as historic NativeVerifier2430.
def lowStep : Code 3 :=
  .compose (add (.var 0)
    (mul (.app bitCode ![.var 2, len (.var 1)]) (sh (.var 1) one)))
def lowCode : Code 2 :=
  .notation (.compose z) lowStep lowStep (.compose (sh (.var 0) one))

theorem mod_double (a k : Nat) :
    a % 2^(k+1) = a % 2^k + a / 2^k % 2 * 2^k := by
  rw [pow_succ]
  have h := Nat.mod_add_div (a % (2^k*2)) (2^k)
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
  rw [Nat.mul_comm (2^k)] at h
  exact h.symm

theorem lowStep_exact (r u a : Nat) :
  evalCode lowStep (push r (push u (fun _=>a))) =
  r + a / 2^u.size % 2 * 2^u.size := by
  change r + evalCode bitCode ![a,u.size] * 2^(u.size * Nat.size 1) = _
  rw [bitCode_exact, Nat.size_one, Nat.mul_one]
  rfl

theorem lowCode_exact (c a : Nat) :
  evalCode lowCode (push c (fun _=>a)) = a % 2^c.size := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hc:c=0
    · subst c
      change recValue _ _ _ _ (tail (push 0 (fun _=>a))) 0 = _
      rw [push_tail, recValue_zero]
      · simp [evalCode,evalTerm,z,Nat.size_zero,Nat.mod_one]
      · exact Nat.zero_le _
    · have hsize:c.size=(c/2).size+1 := by simpa [msp] using size_half c hc
      have hh:=ih (c/2) (by omega)
      change recValue _ _ _ _ (tail (push c (fun _=>a))) c=_
      rw [push_tail,recValue,dif_neg hc]
      have he:recValue (evalCode (.compose z)) (evalCode lowStep) (evalCode lowStep)
        (evalCode (.compose (sh (.var 0) one))) (fun _=>a) (c/2)=a % 2^(c/2).size := by
        simpa only [lowCode,evalCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      rw [lowStep_exact, ←mod_double, ←hsize]
      apply capValue_eq
      change a % 2^c.size ≤ 2^(c.size*Nat.size 1)
      rw [Nat.size_one,Nat.mul_one]
      exact (Nat.mod_lt _ (Nat.pow_pos (by decide))).le

def lowT {n:Nat}(c w:Term n):Term n:=.app lowCode ![c,w]

theorem lowT_exact {n:Nat}(c w:Term n)(x:Args n):
    evalTerm (lowT c w) x=evalTerm w x % 2^(evalTerm c x).size := by
  unfold lowT
  rw [evalTerm,eval_vec2]
  have he:(![evalTerm c x,evalTerm w x]:Args 2)=push (evalTerm c x) (fun _=>evalTerm w x) := by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>rw [Fin.eq_zero j];rfl
  rw [he,lowCode_exact]


-- Actual unbounded counting state is packed below the output.
def two {n}:Term n:=succ one
def bitConst {n}(b:Bool):Term n:=if b then one else z
def countT (b:Bool):Term 3:=add (lowT (.var 2) (.var 0)) (bitConst b)
def emitT (b:Bool):Term 3:=leT (succ (len (.var 1))) (mul two (countT b))
def majStep (b:Bool):Code 3:=.compose
  (add (mul (sh (.var 2) one)
       (add (mul two (ms (.var 0) (len (.var 2)))) (emitT b))) (countT b))
def majSeed:Code 1:=.compose z
def majCap:Code 2:=.compose (mul (sh (.var 1) one) (sh (.var 0) one))
def majLoop:Code 2:=.notation majSeed (majStep false) (majStep true) majCap
def majorityCode:Code 1:=.compose (ms (.app majLoop ![.var 0,.var 0]) (len (.var 0)))

def count (c z:Nat)(b:Bool):Nat:=z%2^c.size+b.toNat
def emit (c z u:Nat)(b:Bool):Nat:=if u.size+1≤2*count c z b then 1 else 0

theorem countT_exact (c s u:Nat)(b:Bool):
    evalTerm (countT b) (push s (push u (fun _=>c)))=count c s b:=by
  have hb:evalTerm (bitConst (n:=3) b) (push s (push u (fun _=>c)))=b.toNat:=by cases b<;>rfl
  change evalTerm (lowT (.var 2) (.var 0)) (push s (push u (fun _=>c)))+
    evalTerm (bitConst b) (push s (push u (fun _=>c)))=_
  rw [lowT_exact,hb]
  rfl

theorem emitT_exact (c s u:Nat)(b:Bool):
    evalTerm (emitT b) (push s (push u (fun _=>c)))=emit c s u b:=by
  change evalTerm (leT (succ (len (.var 1))) (mul two (countT b))) _=_
  unfold leT
  rw [evalTerm,eval_vec2,le_exact]
  change (if u.size+1≤2*evalTerm (countT b) (push s (push u (fun _=>c))) then 1 else 0)=_
  rw [countT_exact]
  rfl

theorem majStep_exact (c s u:Nat)(b:Bool):
    evalCode (majStep b) (push s (push u (fun _=>c)))=
      2^c.size*(2*(s/2^c.size)+emit c s u b)+count c s b:=by
  change 2^(c.size*Nat.size 1)*(2*(s/2^c.size)+evalTerm (emitT b) (push s (push u (fun _=>c))))+
    evalTerm (countT b) (push s (push u (fun _=>c)))=_
  rw [Nat.size_one,Nat.mul_one,countT_exact,emitT_exact]

def majAcc (c y:Nat):Nat :=
  if h:y=0 then 0 else
    let u:=y/2
    let s:=majAcc c u
    let b:=decide (y%2=1)
    2^c.size*(2*(s/2^c.size)+emit c s u b)+count c s b
termination_by y
decreasing_by omega

theorem csize_lt_pow (c:Nat):c.size<2^c.size:=Nat.lt_two_pow_self

theorem majAcc_bound (c y:Nat)(hy:y≤c):
    majAcc c y<2^c.size*2^y.size ∧ majAcc c y%2^c.size≤y.size:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    rw [majAcc]
    split
    · rename_i h;subst y
      simp [Nat.size_zero,Nat.two_pow_pos]
    · rename_i hn
      dsimp only
      have hh:=ih (y/2) (by omega) (by omega)
      have hs:y.size=(y/2).size+1:=by simpa [msp] using size_half y hn
      let b:=decide (y%2=1)
      let s:=majAcc c (y/2)
      let r:=count c s b
      have hr:r≤y.size:=by
        have hb:b.toNat≤1:=by cases b<;>decide
        change s%2^c.size+b.toNat≤y.size
        have hi:=hh.2
        change s%2^c.size≤(y/2).size at hi
        omega
      have hn0:y.size≤c.size:=Nat.size_le_size hy
      have hrc:r<2^c.size:=Nat.lt_of_le_of_lt (hr.trans hn0) (csize_lt_pow c)
      have hd:s/2^c.size<2^(y/2).size:=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [Nat.mul_comm];exact hh.1)
      have hem:emit c s (y/2) b≤1:=by unfold emit;split<;>omega
      have ho:2*(s/2^c.size)+emit c s (y/2) b<2^y.size:=by rw [hs,pow_succ];omega
      change 2^c.size*(2*(s/2^c.size)+emit c s (y/2) b)+r<2^c.size*2^y.size ∧
        (2^c.size*(2*(s/2^c.size)+emit c s (y/2) b)+r)%2^c.size≤y.size
      constructor
      · have hm:=Nat.mul_le_mul_left (2^c.size) (show 2*(s/2^c.size)+emit c s (y/2) b+1≤2^y.size by omega)
        rw [Nat.mul_add,Nat.mul_one] at hm
        omega
      · rw [Nat.mul_comm (2^c.size),Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hrc]
        exact hr

theorem majLoop_exact (c y:Nat)(hy:y≤c):
    evalCode majLoop (push y (fun _=>c))=majAcc c y:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    change recValue (evalCode majSeed) (evalCode (majStep false)) (evalCode (majStep true)) (evalCode majCap) (fun _=>c) y=_
    rw [recValue,majAcc]
    split
    · rename_i h;subst y
      change capValue 0 _=0
      exact capValue_eq (Nat.zero_le _)
    · rename_i hn
      have hh:=ih (y/2) (by omega) (by omega)
      change recValue (evalCode majSeed) (evalCode (majStep false)) (evalCode (majStep true)) (evalCode majCap) (fun _=>c) (y/2)=_ at hh
      dsimp only
      rw [hh]
      have hbound:majAcc c y≤2^c.size*2^y.size:=(majAcc_bound c y hy).1.le
      rw [majAcc,dif_neg hn] at hbound
      dsimp only at hbound
      by_cases h:y%2=0
      · simp only [h,if_true,decide_false] at hbound ⊢
        rw [majStep_exact]
        apply capValue_eq
        change _≤2^(c.size*Nat.size 1)*2^(y.size*Nat.size 1)
        rw [Nat.size_one,Nat.mul_one,Nat.mul_one]
        exact hbound
      · have h1:y%2=1:=by omega
        simp only [h1,Nat.one_ne_zero,if_false,decide_true] at hbound ⊢
        rw [majStep_exact]
        apply capValue_eq
        change _≤2^(c.size*Nat.size 1)*2^(y.size*Nat.size 1)
        rw [Nat.size_one,Nat.mul_one,Nat.mul_one]
        exact hbound

theorem majorityCode_exact (c:Nat):
    evalCode majorityCode (fun _=>c)=majAcc c c/2^c.size:=by
  change evalCode majLoop (fun j=>evalTerm ((![.var 0,.var 0]:Fin 2→Term 1) j) (fun _=>c))/2^c.size=_
  rw [eval_vec2]
  change evalCode majLoop ![c,c]/2^c.size=_
  have he:(![c,c]:Args 2)=push c (fun _=>c):=by
    funext j
    cases j using Fin.cases
    ·rfl
    ·rename_i j;rw [Fin.eq_zero j];rfl
  rw [he,majLoop_exact c c (Nat.le_refl _)]

-- Actual unbounded count carried in the low packed field.
def ones (y:Nat):Nat :=
  if h:y=0 then 0 else ones (y/2)+y%2
termination_by y
decreasing_by omega

theorem bitNat (y:Nat): (decide (y%2=1)).toNat=y%2:=by
  by_cases h:y%2=1
  · simp [h]
  · have he:y%2=0:=by omega
    simp [h,he]

theorem majAcc_count (c y:Nat)(hy:y≤c):
    majAcc c y%2^c.size=ones y:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    rw [majAcc,ones]
    split
    · rename_i h;subst y;simp
    · rename_i hn
      dsimp only
      let b:=decide (y%2=1)
      let s:=majAcc c (y/2)
      have hs:y.size=(y/2).size+1:=by simpa [msp] using size_half y hn
      have hh:=majAcc_bound c (y/2) (by omega: y/2≤c)
      have hr:count c s b≤y.size:=by
        have hi:=hh.2
        change s%2^c.size≤(y/2).size at hi
        change s%2^c.size+b.toNat≤_
        have hb:b.toNat≤1:=by cases b<;>decide
        omega
      have hrc:count c s b<2^c.size:= Nat.lt_of_le_of_lt (hr.trans (Nat.size_le_size hy)) (csize_lt_pow c)
      change (2^c.size*(2*(s/2^c.size)+emit c s (y/2) b)+count c s b)%2^c.size=_
      rw [Nat.mul_comm (2^c.size),Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hrc]
      change s%2^c.size+b.toNat=_
      rw [show s=majAcc c (y/2) by rfl,ih (y/2) (by omega) (by omega),show b.toNat=y%2 from bitNat y]

def majWord (c y:Nat):Nat:=majAcc c y/2^c.size

theorem majWord_step (c y:Nat)(hy:y≤c)(hn:y≠0):
    majWord c y=2*majWord c (y/2)+(if y.size≤2*ones y then 1 else 0):=by
  unfold majWord
  rw [majAcc,dif_neg hn]
  dsimp only
  let b:=decide (y%2=1)
  let s:=majAcc c (y/2)
  have hs:y.size=(y/2).size+1:=by simpa [msp] using size_half y hn
  have hh:=majAcc_bound c (y/2) (by omega: y/2≤c)
  have hr:count c s b≤y.size:=by
    have hi:=hh.2
    change s%2^c.size≤(y/2).size at hi
    change s%2^c.size+b.toNat≤_
    have hb:b.toNat≤1:=by cases b<;>decide
    omega
  have hrc:count c s b<2^c.size:=Nat.lt_of_le_of_lt (hr.trans (Nat.size_le_size hy)) (csize_lt_pow c)
  have he:count c s b=ones y:=by
    change s%2^c.size+b.toNat=_
    have hone:ones y=ones (y/2)+y%2:=by rw [ones,dif_neg hn]
    rw [show s=majAcc c (y/2) by rfl,majAcc_count _ _ (by omega),show b.toNat=y%2 from bitNat y,hone]
  change (2^c.size*(2*(s/2^c.size)+emit c s (y/2) b)+count c s b)/2^c.size=_
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hrc,Nat.zero_add]
  unfold emit
  rw [he,←hs]

theorem majWord_half (c y:Nat)(hy:y≤c):
    majWord c y/2=majWord c (y/2):=by
  by_cases hn:y=0
  · subst y;simp [majWord,majAcc]
  · rw [majWord_step c y hy hn]
    split <;> omega

theorem majWord_skip (c y j:Nat)(hy:y≤c):
    majWord c y/2^j=majWord c (y/2^j):=by
  induction j generalizing y with
  | zero=>simp
  | succ j ih=>
    rw [pow_succ,Nat.mul_comm (2^j) 2,←Nat.div_div_eq_div_mul,majWord_half c y hy,
      ih (y/2) (by omega),Nat.div_div_eq_div_mul]

theorem majorityCode_address (c j:Nat):
    (evalCode majorityCode (fun _=>c)).testBit j=
      decide (c/2^j≠0 ∧ (c/2^j).size≤2*ones (c/2^j)):=by
  rw [majorityCode_exact]
  change (majWord c c).testBit j=_
  rw [Nat.testBit_eq_decide_div_mod_eq,majWord_skip c c j (Nat.le_refl _)]
  by_cases h:c/2^j=0
  · rw [h]
    simp [majWord,majAcc]
  · rw [majWord_step c _ (Nat.div_le_self _ _) h]
    by_cases hp:(c/2^j).size≤2*ones (c/2^j) <;> simp [hp,h] <;> omega

#print axioms majAcc_count
#print axioms majWord_step
#print axioms majWord_half
#print axioms majWord_skip
#print axioms majorityCode_address
#print axioms countT_exact
#print axioms emitT_exact
#print axioms majStep_exact
#print axioms majAcc_bound
#print axioms majLoop_exact
#print axioms majorityCode_exact
end
end D2690
