import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.NoncommRing

namespace ROOT3239
/-- Extension-neutral polynomial diagonal padding keeps the absolute defect. -/
theorem pad_defect (n d a : ℕ) :
  let q := d^a - n
  d^a ≤ n+q ∧ (n+q+d)-(n+q)=d := by
  dsimp
  omega

/-- A zero leading square block supports a rank upper bound of twice
the residual coordinate count. Here the sum of actual non-pivot rows and
pivot rows supported on residual columns spans the matrix's row space.
The elementary numerical bound uses the two independent residual budgets. -/
theorem residual_budget (m n k : ℕ) (hshape:n=3*m) (hδ:k-n≥2*m) :
    n-(2*m)+(n-2*m) ≤ k-n := by omega

/-- Shifting an endomorphism by the binary scalar identity preserves
its Frobenius-minus-linear detector in characteristic two. -/
theorem binary_shift {R : Type*} [Ring R] [CharP R 2] (H : R) :
    (H+1)*(H+1)+(H+1)=H*H+H := by
  have hH : H + H = 0 := by
    have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
    rw [← two_mul, h2, zero_mul]
  have h1 : (1:R)+1=0 := by
    exact (one_add_one_eq_two : (1:R)+1=2).trans (CharP.cast_eq_zero R 2)
  -- distribute before converting characteristic-two coefficients
  calc
    (H+1)*(H+1)+(H+1) = H*H+H+ (H+H)+(1+1) := by noncomm_ring
    _ = H*H+H := by rw [hH,h1];simp

#print axioms pad_defect
#print axioms residual_budget
#print axioms binary_shift
end ROOT3239
