import ResetLatch2716
import ParityCarry2708
import BinaryPVIteration
import BinaryPVCompare
namespace ATG.G2716.Native
open ATG.G2716 ATG.G2708 ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVGrammarBits
noncomputable section

def twoT {n} : Term n := succ one
def fourT {n} : Term n := succ (succ twoT)
def high : Term 2 := bitT (.var 0) one
def low : Term 2 := bitT (.var 0) z

def step0 : Code 2 := .compose (add (mul fourT (.var 0)) (chooseT high one low))
def step1 : Code 2 := .compose (add (mul fourT (.var 0)) (chooseT high z (add twoT low)))
def capCode : Code 1 := .compose (sh (.var 0) twoT)
def latchCode : Code 1 := .notation .zero step0 step1 capCode

def latchWord (y:Nat):Nat :=
  if hy:y=0 then 0 else let a:=latchWord (y/2);4*a+update a (y%2=1)
termination_by y
decreasing_by omega

theorem update_bound (a:Nat) (b:Bool):update a b<4 := by
  unfold update; split <;> split <;> omega

theorem latch_bound (y:Nat):latchWord y<2^(y.size*2) := by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    rw [latchWord]; split
    · rename_i h;subst y;simp
    · rename_i hy
      have hh:=ih (y/2) (by omega)
      have hs:y.size=(y/2).size+1:=by simpa [msp] using size_half y hy
      rw [hs,show ((y/2).size+1)*2=(y/2).size*2+2 by omega,pow_add]
      have hb:=update_bound (latchWord (y/2)) (y%2=1)
      dsimp only
      norm_num
      omega

theorem low_exact (e:Args 2):evalTerm (low : Term 2) e=e 0%2:=by
  unfold low bitT
  rw [evalTerm,eval_vec2,bitCode_exact]
  change e 0/2^0%2=_;simp

theorem high_exact (e:Args 2):evalTerm (high : Term 2) e=e 0/2%2:=by
  unfold high bitT
  rw [evalTerm,eval_vec2,bitCode_exact]
  change e 0/2^1%2=_;simp

theorem step0_exact (a u:Nat) : evalCode step0 (push a (push u (fun j:Fin 0=>j.elim0)))=4*a+update a false := by
  let e:=push a (push u (fun j:Fin 0=>j.elim0))
  change 4*a+evalTerm (chooseT high one low) e=_
  unfold chooseT
  rw [evalTerm,eval_vec3,choose_exact,high_exact,low_exact]
  change 4*a+(if a/2%2=0 then a%2 else 1)=_
  unfold update;simp only [Bool.false_eq_true,if_false]
  by_cases h:a/2%2=1 <;> split <;> omega

theorem step1_exact (a u:Nat) : evalCode step1 (push a (push u (fun j:Fin 0=>j.elim0)))=4*a+update a true := by
  let e:=push a (push u (fun j:Fin 0=>j.elim0))
  change 4*a+evalTerm (chooseT high z (add twoT low)) e=_
  unfold chooseT
  rw [evalTerm,eval_vec3,choose_exact,high_exact]
  change 4*a+(if a/2%2=0 then 2+evalTerm low e else 0)=_
  rw [low_exact];change 4*a+(if a/2%2=0 then 2+a%2 else 0)=_
  unfold update;simp only [if_true]
  by_cases h:a/2%2=1 <;> split <;> omega

theorem latchCode_exact (y:Nat):evalCode latchCode (fun _=>y)=latchWord y := by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    let e:Args 0:=fun j=>j.elim0
    have he:(fun _ : Fin 1=>y)=push y e := by
      funext j;cases j using Fin.cases
      · rfl
      · rename_i k;exact Fin.elim0 k
    rw [he]
    change recValue (evalCode .zero) (evalCode step0) (evalCode step1) (evalCode capCode) e y=_
    rw [recValue,latchWord]
    split
    · rename_i hy;subst y;rfl
    · rename_i hy
      have hh:=ih (y/2) (by omega)
      have he0:(fun _ : Fin 1=>y/2)=push (y/2) e:=by
        funext j;cases j using Fin.cases
        · rfl
        · rename_i k;exact Fin.elim0 k
      rw [he0] at hh
      change recValue (evalCode .zero) (evalCode step0) (evalCode step1) (evalCode capCode) e (y/2)=_ at hh
      dsimp only
      rw [hh]
      have hb:=latch_bound y
      rw [latchWord,dif_neg hy] at hb
      dsimp only at hb
      by_cases h:y%2=0
      · simp only [h,if_true,zero_ne_one,decide_false] at hb ⊢
        rw [step0_exact]
        apply capValue_eq
        change 4*latchWord (y/2)+update (latchWord (y/2)) false≤2^(y.size*(2:Nat).size)
        rw [show (2:Nat).size=2 by simpa using (Nat.size_pow : (2 ^ 1 : Nat).size = 1+1)]
        exact hb.le
      · have h1:y%2=1:=by omega
        simp only [h1,one_ne_zero,if_false,decide_true] at hb ⊢
        rw [step1_exact]
        apply capValue_eq
        change 4*latchWord (y/2)+update (latchWord (y/2)) true≤2^(y.size*(2:Nat).size)
        rw [show (2:Nat).size=2 by simpa using (Nat.size_pow : (2 ^ 1 : Nat).size = 1+1)]
        exact hb.le

theorem latchStep (a:Nat) (b:Bool) : latchWord (b.toNat+2*a)=4*latchWord a+update (latchWord a) b := by
  by_cases h:b.toNat+2*a=0
  · cases b
    · simp at h;subst a;simp [latchWord,update]
    · simp at h
  · rw [latchWord,dif_neg h]
    have hd:(b.toNat+2*a)/2=a:=by cases b <;> simp <;> omega
    rw [hd]
    cases b <;> simp <;> omega

-- The emitted low state is exactly the finite-state scan of actual input bits.
theorem actual_word (xs:List Bool) : latchWord (inputWord xs)=ATG.G2716.scan 0 xs.reverse := by
  induction xs with
  | nil=>simp [inputWord,latchWord,ATG.G2716.scan]
  | cons b bs ih=>
    rw [inputWord,latchStep,ih,List.reverse_cons]
    have aux:∀ (as:List Bool) (z:Nat), ATG.G2716.scan z (as++[b])=
        4*ATG.G2716.scan z as+update (ATG.G2716.scan z as) b := by
      intro as;induction as with
      | nil=>intro z;rfl
      | cons a as ih=>intro z;exact ih _
    rw [aux]

theorem actualState (xs:List Bool): evalCode latchCode (fun _=>inputWord xs)%4=enc (run zero xs.reverse) := by
  rw [latchCode_exact,actual_word]
  exact scan_state zero 0 xs.reverse (by decide)

#print axioms latch_bound
#print axioms low_exact
#print axioms high_exact
#print axioms step0_exact
#print axioms step1_exact
#print axioms latchCode_exact
#print axioms latchStep
#print axioms actual_word
#print axioms actualState
end
end ATG.G2716.Native
