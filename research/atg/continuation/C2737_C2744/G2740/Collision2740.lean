import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace ATG.G2740.Collision
open scoped BigOperators

variable {T:Type} [Fintype T]
/-- Collision over all targets dominates squared mass of ANY menu divided
by menu size, even if menu/data itself inaccessible to the distinguisher. -/
theorem collision_mass (p:T→ℝ)(S:Finset T):
    (∑ y∈S,p y)^2 ≤ (S.card:ℝ)*(∑ y: T,p y^2) := by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq S p (fun _=> (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have hs:(∑ y∈S,p y^2)≤∑ y: T,p y^2:=by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro i h1 h2;exact sq_nonneg _
  calc
    _ ≤ (∑ y∈S,p y^2)*(S.card:ℝ) := h
    _ ≤ (∑ y:T,p y^2)*(S.card:ℝ) := mul_le_mul_of_nonneg_right hs (by exact_mod_cast Nat.zero_le S.card)
    _ = _ := mul_comm _ _

#print axioms collision_mass
end ATG.G2740.Collision
