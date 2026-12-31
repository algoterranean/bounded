import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic

namespace ATG.Width3282
open scoped BigOperators
variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Field K]
/-- Identity cut factorization forces prefix rows independent:
multiply a putative dependency by the suffix-column family. -/
theorem identity_prefix_coeff (A : I→J→K) (B : J→I→K)
    (cut : ∀ i l, ∑ j,A i j*B j l = if i=l then 1 else 0)
    (c : I→K) (dep : ∀j, ∑ i,c i*A i j=0) : ∀i,c i=0 := by
  intro l
  have h : (∑ j,(∑ i,c i*A i j)*B j l)=0 := by simp [dep]
  simp only [Finset.sum_mul,mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp only [←Finset.mul_sum,cut] at h
  rw [Finset.sum_eq_single l] at h
  · simpa using h
  · intro b _ hb;simp [hb]
  · simp

theorem local_and_distribute (a b c d : Bool) :
    (Bool.xor a b && Bool.xor c d) =
      Bool.xor (Bool.xor (a&&c) (a&&d)) (Bool.xor (b&&c) (b&&d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem eq_gate (x y : Bool) : !(Bool.xor x y)=true ↔ x=y := by
  cases x <;> cases y <;> decide

theorem selected_probe (b:Bool)(a z:Nat) :
    ((List.replicate a true)++[b]++List.replicate z true).all id=b := by
  simp

theorem gate_schedule_same {S A : Type} (step : S→A→S)
    (a b : S) (h : a=b) (w : List A) :
    List.foldl step a w=List.foldl step b w := by rw [h]

#print axioms identity_prefix_coeff
#print axioms local_and_distribute
#print axioms eq_gate
#print axioms selected_probe
#print axioms gate_schedule_same
end ATG.Width3282
