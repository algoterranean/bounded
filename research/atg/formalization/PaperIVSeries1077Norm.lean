import PaperIVSeries1077
import Mathlib.Algebra.Polynomial.Degree.Domain

namespace ATG.PaperIVSeries1077

open Polynomial

/-- The norm of a reduced linear expression A(z)+B(z)u in the elliptic
Artin–Schreier coordinate ring has a nonzero literal polynomial whenever
at least one coefficient polynomial is nonzero.

This is a direct degree comparison, independent of any assumption that
u is algebraic of degree two; it holds over every integral domain. -/
theorem norm_polynomial_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    (A B : Polynomial K) (h : A ≠ 0 ∨ B ≠ 0) :
    A^2+A*B+B^2*X^3 ≠ 0 := by
  by_cases hb : B = 0
  · simp only [hb, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    exact pow_ne_zero _ (h.resolve_right (fun hne => hne hb))
  have hc : (B^2*X^3 : Polynomial K).natDegree = 2*B.natDegree+3 := by
    rw [natDegree_mul (pow_ne_zero _ hb) (pow_ne_zero _ X_ne_zero),
        natDegree_pow,natDegree_X_pow]
  have ha : (A^2).natDegree = 2*A.natDegree := natDegree_pow _ _
  have hm : (A*B).natDegree ≤ A.natDegree+B.natDegree := natDegree_mul_le
  by_cases hlarge : A.natDegree ≥ B.natDegree+2
  · have hsmall : (A*B+B^2*X^3).natDegree < (A^2).natDegree := by
      have hh := natDegree_add_le (A*B) (B^2*X^3)
      rw [max_def] at hh
      split at hh <;> omega
    have he : (A^2+A*B+B^2*X^3).natDegree = 2*A.natDegree := by
      rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt hsmall,ha]
    intro hz
    rw [hz,natDegree_zero] at he
    omega
  · have hsmall : (A^2+A*B).natDegree < (B^2*X^3).natDegree := by
      have hh := natDegree_add_le (A^2) (A*B)
      rw [max_def] at hh
      split at hh <;> omega
    have he : (A^2+A*B+B^2*X^3).natDegree = 2*B.natDegree+3 := by
      rw [natDegree_add_eq_right_of_natDegree_lt hsmall,hc]
    intro hz
    rw [hz,natDegree_zero] at he
    omega

/-- No reduced nonzero linear expression vanishes in any commutative
characteristic-two extension in which z has injective polynomial
evaluation and u satisfies the literal cubic Artin–Schreier equation. -/
theorem reduced_linear_ne_zero {K R : Type*} [CommRing K] [IsDomain K]
    [CommRing R] [CharP R 2] (ev : Polynomial K →+* R)
    (hev : Function.Injective ev) (u : R)
    (hu : u^2+u=(ev X)^3) (A B : Polynomial K)
    (h : A ≠ 0 ∨ B ≠ 0) : ev A + ev B*u ≠ 0 := by
  intro hzero
  have hn := norm_identity (ev A) (ev B) u (ev X) hu
  rw [hzero,zero_mul] at hn
  have hv : ev (A^2+A*B+B^2*X^3) = 0 := by
    simpa only [map_add,map_mul,map_pow] using hn.symm
  have hz : A^2+A*B+B^2*X^3 = 0 := hev (by simpa only [map_zero] using hv)
  exact norm_polynomial_ne_zero A B h hz

end ATG.PaperIVSeries1077
