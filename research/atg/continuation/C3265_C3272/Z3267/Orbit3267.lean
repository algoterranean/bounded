import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ATG.Orbit3267
open scoped BigOperators

variable {R:Type} [CommSemiring R]
variable {I J K L P:Type} [Fintype I] [Fintype L]

/-- Actual CP sum intertwines a mode matrix multiplication.  This
normalizes genuine witness fibers, not only a rank invariant. -/
theorem first_mode
    (A:P→I→R)(u:L→I→R)(v:L→J→R)(w:L→K→R)(i:P)(j:J)(k:K) :
    (∑ a:I, A i a * (∑ l:L,u l a*v l j*w l k)) =
    ∑ l:L, (∑ a:I,A i a*u l a)*v l j*w l k := by
  classical
  calc
    _ = ∑ a:I,∑ l:L,A i a*(u l a*v l j*w l k) := by
      simp only [Finset.mul_sum]
    _ = ∑ l:L,∑ a:I,A i a*(u l a*v l j*w l k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [Finset.sum_mul,mul_assoc]

#print axioms first_mode
end ATG.Orbit3267
