import ParityCarry2708
import BinaryPVIteration
import BinaryPVCompare
namespace ATG.G2708.Native
open ATG.G2708 ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVGrammarBits
noncomputable section

def twoT {n} : Term n := succ one
def threeT {n} : Term n := succ twoT
def fourT {n} : Term n := succ threeT

def evenCode : Code 2 := .compose
  (add (mul fourT (.var 0)) (chooseT (bitT (.var 0) z) threeT z))
def oddCode : Code 2 := .compose
  (add (mul fourT (.var 0)) (chooseT (bitT (.var 0) z) z threeT))
def capCode : Code 1 := .compose (sh (.var 0) twoT)

/-- Actual one-bit finite-state recursion, with a 2-bit radix block emission
0 or 3. The low output bit stores updated parity. -/
def expandCode : Code 1 := .notation .zero evenCode oddCode capCode

def expandWord (y:Nat):Nat :=
  if hy:y=0 then 0 else
    let a:=expandWord (y/2)
    4*a+(if y%2=0 then (if a%2=0 then 0 else 3)
         else (if a%2=0 then 3 else 0))
termination_by y
decreasing_by omega

theorem exp_bound (y:Nat) : expandWord y<2^(y.size*2) := by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    rw [expandWord]
    split
    · rename_i h; subst y; simp
    · rename_i hy
      have hh:=ih (y/2) (by omega)
      have hs:y.size=(y/2).size+1:=by simpa [msp] using size_half y hy
      rw [hs,show ((y/2).size+1)*2=(y/2).size*2+2 by omega,pow_add]
      have hb:(if y%2=0 then (if expandWord (y/2)%2=0 then 0 else 3)
          else (if expandWord (y/2)%2=0 then 3 else 0))≤3 := by
        split <;> split <;> omega
      dsimp only
      norm_num
      omega

theorem even_exact (a u:Nat) :
    evalCode evenCode (push a (push u (fun j:Fin 0=>j.elim0)))=
      4*a+(if a%2=0 then 0 else 3) := by
  let e:=push a (push u (fun j:Fin 0=>j.elim0))
  change 4*a+evalTerm (chooseT (bitT (.var 0) z) threeT z) e=_
  unfold chooseT
  rw [evalTerm,eval_vec3,choose_exact]
  unfold bitT
  rw [evalTerm,eval_vec2,bitCode_exact]
  change 4*a+(if a/2^0%2=0 then 0 else 3)=_
  simp

theorem odd_exact (a u:Nat) :
    evalCode oddCode (push a (push u (fun j:Fin 0=>j.elim0)))=
      4*a+(if a%2=0 then 3 else 0) := by
  let e:=push a (push u (fun j:Fin 0=>j.elim0))
  change 4*a+evalTerm (chooseT (bitT (.var 0) z) z threeT) e=_
  unfold chooseT
  rw [evalTerm,eval_vec3,choose_exact]
  unfold bitT
  rw [evalTerm,eval_vec2,bitCode_exact]
  change 4*a+(if a/2^0%2=0 then 3 else 0)=_
  simp

theorem expandCode_exact (y:Nat):
    evalCode expandCode (fun _=>y)=expandWord y := by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    let e:Args 0:=fun j=>j.elim0
    have he:(fun _ : Fin 1=>y)=push y e := by
      funext j;cases j using Fin.cases
      · rfl
      · rename_i k;exact Fin.elim0 k
    rw [he]
    change recValue (evalCode .zero) (evalCode evenCode) (evalCode oddCode) (evalCode capCode) e y=_
    rw [recValue,expandWord]
    split
    · rename_i hy;subst y;rfl
    · rename_i hy
      have hh:=ih (y/2) (by omega)
      have he0:(fun _ : Fin 1=>y/2)=push (y/2) e:=by
        funext j;cases j using Fin.cases
        · rfl
        · rename_i k;exact Fin.elim0 k
      rw [he0] at hh
      change recValue (evalCode .zero) (evalCode evenCode) (evalCode oddCode) (evalCode capCode) e (y/2)=_ at hh
      dsimp only
      rw [hh]
      have hb:=exp_bound y
      rw [expandWord,dif_neg hy] at hb
      dsimp only at hb
      by_cases h:y%2=0
      · simp only [h,if_true] at hb ⊢
        rw [even_exact]
        apply capValue_eq
        change 4*expandWord (y/2)+(if expandWord (y/2)%2=0 then 0 else 3)≤2^(y.size*(2:Nat).size)
        rw [show (2:Nat).size=2 by simpa using (Nat.size_pow : (2 ^ 1 : Nat).size = 1+1)]
        exact hb.le
      · simp only [h,if_false] at hb ⊢
        rw [odd_exact]
        apply capValue_eq
        change 4*expandWord (y/2)+(if expandWord (y/2)%2=0 then 3 else 0)≤2^(y.size*(2:Nat).size)
        rw [show (2:Nat).size=2 by simpa using (Nat.size_pow : (2 ^ 1 : Nat).size = 1+1)]
        exact hb.le

theorem expStep (a:Nat) (b:Bool) :
    expandWord (b.toNat+2*a)=4*expandWord a+
      (if b then (if expandWord a%2=0 then 3 else 0)
        else (if expandWord a%2=0 then 0 else 3)) := by
  by_cases h:b.toNat+2*a=0
  · cases b
    · simp at h
      subst a
      simp [expandWord]
    · simp at h
  · rw [expandWord,dif_neg h]
    have hd:(b.toNat+2*a)/2=a:=by cases b <;> simp <;> omega
    rw [hd]
    cases b <;> simp <;> omega

theorem actual_word (xs:List Bool) :
    expandWord (inputWord xs)=expanded (scan xs) := by
  induction xs with
  | nil=>simp [inputWord,expanded,scan,expandWord]
  | cons b bs ih =>
    rw [inputWord,expStep,ih,expanded_low]
    simp only [scan,expanded,parity]
    cases b <;> cases parity bs <;> simp <;> omega

theorem actualSource (xs:List Bool) :
    evalCode .mul ![2,evalCode expandCode (fun _=>inputWord xs)] =
      rawPack (scan xs) := by
  change 2*evalCode expandCode (fun _=>inputWord xs)=_
  rw [expandCode_exact,actual_word,raw_mul]

#print axioms exp_bound
#print axioms even_exact
#print axioms odd_exact
#print axioms expandCode_exact
#print axioms expStep
#print axioms actual_word
#print axioms actualSource
end
end ATG.G2708.Native
