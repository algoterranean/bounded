import BinaryPVIteration
import BinaryPVCompare
namespace D2674
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVGrammarBits
noncomputable section

-- Emit the updated prefix parity at each actual input bit. The
-- low output bit is precisely the current finite-control state.
def parSeed:Code 0:=.zero
def parEven:Code 2:=.compose (add (mul (succ one) (.var 0)) (bitT (.var 0) z))
def parOdd:Code 2:=.compose (add (mul (succ one) (.var 0)) (chooseT (bitT (.var 0) z) z one))
def parCap:Code 1:=.compose (sh (.var 0) one)
def parCode:Code 1:=.notation parSeed parEven parOdd parCap

def parWord (y:Nat) : Nat :=
  if h:y=0 then 0 else
    let z:=parWord (y/2)
    2*z + if y%2=0 then z%2 else if z%2=0 then 1 else 0
termination_by y
decreasing_by omega

theorem word_bound (y:Nat):parWord y<2^y.size:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    rw [parWord]
    split
    · rename_i h
      subst y
      simp [Nat.size_zero]
    · rename_i hn
      have hi:=ih (y/2) (by omega)
      have hs:y.size=(y/2).size+1:=by simpa [msp] using size_half y hn
      rw [hs,pow_succ]
      have hb:(if y%2=0 then parWord (y/2)%2 else if parWord (y/2)%2=0 then 1 else 0) ≤ 1 := by
        split <;> (try split) <;> omega
      dsimp only
      omega

theorem parEven_exact (a u:Nat) : evalCode parEven (push a (push u (fun j:Fin 0=>j.elim0)))=2*a+a%2 := by
  change evalTerm (add (mul (succ one) (.var 0)) (bitT (.var 0) z)) _=_
  rw [show evalTerm (add (mul (succ one) (.var 0)) (bitT (.var 0) z)) (push a (push u (fun j:Fin 0=>j.elim0))) =
    2*a+evalTerm (bitT (.var 0) z) (push a (push u (fun j:Fin 0=>j.elim0))) by rfl]
  unfold bitT
  rw [evalTerm,eval_vec2,bitCode_exact]
  change 2*a+a/2^0%2=2*a+a%2
  simp

theorem parOdd_exact (a u:Nat) : evalCode parOdd (push a (push u (fun j:Fin 0=>j.elim0)))=2*a+(if a%2=0 then 1 else 0) := by
  let e:=push a (push u (fun j:Fin 0=>j.elim0))
  change 2*a+evalTerm (chooseT (bitT (.var 0) z) z one) e=_
  unfold chooseT
  rw [evalTerm,eval_vec3,choose_exact]
  unfold bitT
  rw [evalTerm,eval_vec2,bitCode_exact]
  simp [msp]
  change (if a/2^0%2=0 then 1 else 0)=(if a%2=0 then 1 else 0)
  simp

theorem parCode_exact (y:Nat):evalCode parCode (fun _=>y)=parWord y:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    let x:Args 0:=fun j=>j.elim0
    have he:(fun _ : Fin 1=>y)=push y x:=by
      funext j
      cases j using Fin.cases
      · rfl
      · rename_i k;exact Fin.elim0 k
    rw [he]
    change recValue (evalCode parSeed) (evalCode parEven) (evalCode parOdd) (evalCode parCap) x y=_
    rw [recValue,parWord]
    split
    · rename_i hy
      subst y
      rfl
    · rename_i hy
      have hh:=ih (y/2) (by omega)
      have he0:(fun _ : Fin 1=>y/2)=push (y/2) x:=by
        funext j
        cases j using Fin.cases
        · rfl
        · rename_i k;exact Fin.elim0 k
      rw [he0] at hh
      change recValue (evalCode parSeed) (evalCode parEven) (evalCode parOdd) (evalCode parCap) x (y/2)=_ at hh
      dsimp only
      rw [hh]
      have hb:=word_bound y
      rw [parWord,dif_neg hy] at hb
      dsimp only at hb
      by_cases hpar:y%2=0
      · simp only [hpar,if_true]
        rw [parEven_exact]
        apply capValue_eq
        change 2*parWord (y/2)+parWord (y/2)%2≤2^(y.size*Nat.size 1)
        rw [Nat.size_one,Nat.mul_one]
        simp only [hpar,if_true] at hb
        exact hb.le
      · simp only [hpar,if_false]
        rw [parOdd_exact]
        apply capValue_eq
        change 2*parWord (y/2)+(if parWord (y/2)%2=0 then 1 else 0)≤2^(y.size*Nat.size 1)
        rw [Nat.size_one,Nat.mul_one]
        simp only [hpar,if_false] at hb
        exact hb.le

-- All two-state maps, including noninvertible resets.  The actual
-- low output bit stores the finite control; each branch appends the
-- next state. No arbitrary transition-code premise is assumed.
def boolT {n:Nat} (b:Bool):Term n:=if b then one else z
def transStep (p:Bool→Bool):Code 2:=.compose
  (add (mul (succ one) (.var 0))
    (chooseT (bitT (.var 0) z) (boolT (p true)) (boolT (p false))))
def transCode (p0 p1:Bool→Bool):Code 1:=.notation parSeed (transStep p0) (transStep p1) parCap

def nextBit (p:Bool→Bool)(a:Nat):Nat :=
  if a%2=0 then (p false).toNat else (p true).toNat

theorem eval_boolT {n:Nat} (b:Bool)(e:Args n):
    evalTerm (boolT b) e=b.toNat := by cases b <;> rfl

theorem transStep_exact (p:Bool→Bool)(a u:Nat) :
    evalCode (transStep p) (push a (push u (fun j:Fin 0=>j.elim0)))=2*a+nextBit p a := by
  let e:=push a (push u (fun j:Fin 0=>j.elim0))
  change 2*a+evalTerm (chooseT (bitT (.var 0) z) (boolT (p true)) (boolT (p false))) e=_
  unfold chooseT
  rw [evalTerm,eval_vec3,choose_exact,eval_boolT,eval_boolT]
  unfold bitT
  rw [evalTerm,eval_vec2,bitCode_exact]
  change 2*a+(if a/2^0%2=0 then (p false).toNat else (p true).toNat)=_
  simp [nextBit]

def transWord (p0 p1:Bool→Bool) (y:Nat):Nat :=
  if h:y=0 then 0 else
    let z:=transWord p0 p1 (y/2)
    2*z+nextBit (if y%2=0 then p0 else p1) z
termination_by y
decreasing_by omega

theorem transWord_bound (p0 p1:Bool→Bool)(y:Nat):
    transWord p0 p1 y<2^y.size:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    rw [transWord]
    split
    · rename_i h;subst y;simp [Nat.size_zero]
    · rename_i hn
      have hi:=ih (y/2) (by omega)
      have hs:y.size=(y/2).size+1:=by simpa [msp] using size_half y hn
      rw [hs,pow_succ]
      have hb:nextBit (if y%2=0 then p0 else p1) (transWord p0 p1 (y/2))≤1 := by
        unfold nextBit
        split <;> cases (if y%2=0 then p0 else p1) _ <;> decide
      dsimp only
      omega

theorem transCode_exact (p0 p1:Bool→Bool) (y:Nat):
    evalCode (transCode p0 p1) (fun _=>y)=transWord p0 p1 y:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    let x:Args 0:=fun j=>j.elim0
    have he:(fun _ : Fin 1=>y)=push y x:=by
      funext j
      cases j using Fin.cases
      · rfl
      · rename_i k;exact Fin.elim0 k
    rw [he]
    change recValue (evalCode parSeed) (evalCode (transStep p0)) (evalCode (transStep p1)) (evalCode parCap) x y=_
    rw [recValue,transWord]
    split
    · rename_i hy;subst y;rfl
    · rename_i hy
      have hh:=ih (y/2) (by omega)
      have he0:(fun _ : Fin 1=>y/2)=push (y/2) x:=by
        funext j
        cases j using Fin.cases
        · rfl
        · rename_i k;exact Fin.elim0 k
      rw [he0] at hh
      change recValue (evalCode parSeed) (evalCode (transStep p0)) (evalCode (transStep p1)) (evalCode parCap) x (y/2)=_ at hh
      dsimp only
      rw [hh]
      have hb:=transWord_bound p0 p1 y
      rw [transWord,dif_neg hy] at hb
      dsimp only at hb
      by_cases h:y%2=0
      · simp only [h,if_true] at hb ⊢
        rw [transStep_exact]
        apply capValue_eq
        change 2*transWord p0 p1 (y/2)+nextBit p0 (transWord p0 p1 (y/2))≤2^(y.size*Nat.size 1)
        rw [Nat.size_one,Nat.mul_one]
        exact hb.le
      · simp only [h,if_false] at hb ⊢
        rw [transStep_exact]
        apply capValue_eq
        change 2*transWord p0 p1 (y/2)+nextBit p1 (transWord p0 p1 (y/2))≤2^(y.size*Nat.size 1)
        rw [Nat.size_one,Nat.mul_one]
        exact hb.le

theorem transWord_low (p0 p1:Bool→Bool)(y:Nat)(hy:y≠0):
    transWord p0 p1 y%2=nextBit (if y%2=0 then p0 else p1) (transWord p0 p1 (y/2)):=by
  rw [transWord,dif_neg hy]
  dsimp only
  have hb:nextBit (if y%2=0 then p0 else p1) (transWord p0 p1 (y/2))<2 := by
    unfold nextBit
    split <;> cases (if y%2=0 then p0 else p1) _ <;> decide
  omega

theorem transWord_half (p0 p1:Bool→Bool)(y:Nat):
    transWord p0 p1 y/2=transWord p0 p1 (y/2):=by
  rw [transWord]
  split
  · rename_i h; subst y
    rw [show 0/2=0 by decide, transWord]
    simp
  · dsimp only
    have hb:nextBit (if y%2=0 then p0 else p1) (transWord p0 p1 (y/2))<2:=by
      unfold nextBit
      split <;> cases (if y%2=0 then p0 else p1) _ <;> decide
    omega

theorem transWord_skip (p0 p1:Bool→Bool)(y j:Nat):
    transWord p0 p1 y /2^j=transWord p0 p1 (y/2^j):=by
  induction j generalizing y with
  | zero=>simp
  | succ j ih=>
    rw [pow_succ,Nat.mul_comm (2^j) 2,←Nat.div_div_eq_div_mul,
      transWord_half,ih,Nat.div_div_eq_div_mul]

theorem transCode_address (p0 p1:Bool→Bool)(y j:Nat):
    (evalCode (transCode p0 p1) (fun _=>y)).testBit j=
      decide (transWord p0 p1 (y/2^j)%2=1):=by
  rw [transCode_exact,Nat.testBit_eq_decide_div_mod_eq,transWord_skip]

#print axioms transWord_half
#print axioms transWord_skip
#print axioms transCode_address
#print axioms transStep_exact
#print axioms transWord_bound
#print axioms transCode_exact
#print axioms transWord_low
#print axioms word_bound
#print axioms parEven_exact
#print axioms parOdd_exact
#print axioms parCode_exact
end
end D2674
