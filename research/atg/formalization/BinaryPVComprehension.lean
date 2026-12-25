import BinaryPVIteration

/-! Genuine bounded bit-comprehension code. The raw notation predecessor
of the clock supplies the weight 2^j by the actual smash symbol,
not an arbitrary exponentiation operation. -/
namespace ATG.BinaryPVComprehension
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut ATG.BinaryPVIteration
noncomputable section
set_option maxHeartbeats 1200000

def packed {n:Nat}(p:Code (n+1))(x:Args n):Nat→Nat
  | 0=>0
  | j+1=>packed p x j+evalCode p (push j x)*2^j

def packedStep {n:Nat}(p:Code (n+1)):Code (n+2):=
  .compose (add (.var 0)
    (mul (.app p (Fin.cases (len (.var 1)) (fun j=>.var j.succ.succ)))
      (sh (.var 1) one)))

def packedCode {n:Nat}(p:Code (n+1)):Code (n+1):=
  .notation (.compose z) (packedStep p) (packedStep p) (.compose (sh (.var 0) one))

theorem packed_lt {n:Nat}(p:Code (n+1))(x:Args n)(hp:∀ j,evalCode p (push j x)≤1)(j:Nat):
    packed p x j<2^j:=by
  induction j with
  | zero=>simp [packed]
  | succ j ih=>
    rw [packed,pow_succ]
    have hle:evalCode p (push j x)*2^j≤2^j:=by
      simpa using Nat.mul_le_mul_right (2^j) (hp j)
    omega

theorem packedStep_exact {n:Nat}(p:Code (n+1))(z u:Nat)(x:Args n):
    evalCode (packedStep p) (stepArgs z u x)=z+evalCode p (push u.size x)*2^u.size:=by
  change z+evalCode p (fun j=>evalTerm (Fin.cases (len (.var 1)) (fun j=>.var j.succ.succ) j) (stepArgs z u x))*2^(u.size*Nat.size 1)=_
  rw [Nat.size_one,Nat.mul_one]
  congr 2
  congr 1
  funext j
  cases j using Fin.cases <;>rfl

theorem packed_exact {n:Nat}(p:Code (n+1))(x:Args n)(hp:∀ j,evalCode p (push j x)≤1)(c:Nat):
    evalCode (packedCode p) (push c x)=packed p x c.size:=by
  induction c using Nat.strong_induction_on with
  | h c ih=>
    by_cases hc:c=0
    · subst c
      change recValue _ _ _ _ (tail (push 0 x)) 0=packed p x (Nat.size 0)
      rw [Nat.size_zero,packed]
      rw [push_tail,recValue_zero]
      · rfl
      · change 0≤2^(Nat.size 0*Nat.size 1)
        exact Nat.zero_le _
    · have hsize:c.size=(c/2).size+1:=by simpa [msp] using size_half c hc
      have hh:=ih (c/2) (by omega)
      change recValue _ _ _ _ (tail (push c x)) c=packed p x c.size
      rw [push_tail,recValue,dif_neg hc]
      have he:recValue (evalCode (.compose z)) (evalCode (packedStep p)) (evalCode (packedStep p))
        (evalCode (.compose (sh (.var 0) one))) x (c/2)=packed p x (c/2).size:=by
        simpa only [packedCode,evalCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      change capValue (evalCode (packedStep p) (stepArgs (packed p x (c/2).size) (c/2) x))
        (evalCode (.compose (sh (.var 0) one)) (push c x))=_
      rw [packedStep_exact,←show packed p x ((c/2).size+1)=packed p x (c/2).size+evalCode p (push (c/2).size x)*2^(c/2).size by rfl,←hsize]
      apply capValue_eq
      change packed p x c.size≤2^(c.size*Nat.size 1)
      rw [Nat.size_one,Nat.mul_one]
      exact (packed_lt p x hp c.size).le

#print axioms packed_lt
#print axioms packedStep_exact
#print axioms packed_exact
end
end ATG.BinaryPVComprehension
