import PaperIVSeries1077Norm
import Mathlib.Algebra.Polynomial.Coeff

namespace ATG.PaperIVSeries1077

open Polynomial

/-- Materialize precisely the finite coefficient prefix, not an abstract
supplied polynomial whose coefficients are assumed to be correct. -/
noncomputable def prefixPoly (f : Nat → F₂) (N : Nat) : Polynomial F₂ :=
  ∑ i ∈ Finset.range (N+1), monomial i (f i)

theorem prefixPoly_coeff (f : Nat → F₂) (N i : Nat) (hi : i ≤ N) :
    (prefixPoly f N).coeff i = f i := by
  unfold prefixPoly
  rw [finset_sum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [coeff_monomial,hji]
  · intro hmem
    exact (hmem (Finset.mem_range.mpr (by omega))).elim

theorem polynomial_coeff_cauchy (a b : Polynomial F₂) (n : Nat) :
    (a*b).coeff n = cauchy a.coeff b.coeff n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.coeff i * b.coeff j)]
  rfl

/-- The actual finite root of z³ through degree N, with every coefficient
of the residual certified zero. No assumed root equation. -/
noncomputable def prefixRoot (z : Polynomial F₂) (N : Nat) : Polynomial F₂ :=
  prefixPoly (rootCoeff (z^3).coeff) N

theorem prefixRoot_residual (z : Polynomial F₂) (hz : z.coeff 0 = 0)
    (N i : Nat) (hi : i ≤ N) :
    ((prefixRoot z N)^2+prefixRoot z N-z^3).coeff i = 0 := by
  have h0 : (z^3).coeff 0 = 0 := by
    simp [pow_succ, coeff_mul, hz]
  have he : ((prefixRoot z N)^2).coeff i =
      cauchy (rootCoeff (z^3).coeff) (rootCoeff (z^3).coeff) i := by
    rw [pow_two, polynomial_coeff_cauchy]
    apply cauchy_prefix_congr
    · intro j hj
      exact prefixPoly_coeff _ _ _ (le_trans hj hi)
    · intro j hj
      exact prefixPoly_coeff _ _ _ (le_trans hj hi)
  rw [coeff_sub,coeff_add,he]
  change _+(prefixPoly (rootCoeff (z^3).coeff) N).coeff i-_ = 0
  rw [prefixPoly_coeff _ _ _ hi,rootCoeff_actual_square _ h0,sub_self]

/-- Norm identity with an explicit error term. The error term carries
every coefficient of the omitted high-degree AS residual. -/
theorem norm_with_residual {R : Type*} [CommRing R] [CharP R 2]
    (a b u z : R) :
    (a+b*u)*(a+b*(u+1)) =
      (a^2+a*b+b^2*z^3)+b^2*(u^2+u-z^3) := by
  have hz : a*b*u+a*b*u = 0 := by
    rw [← two_mul, CharP.ofNat_eq_zero R 2,zero_mul]
  calc
    _ = (a^2+a*b+b^2*z^3)+b^2*(u^2+u-z^3)+(a*b*u+a*b*u) := by ring
    _ = _ := by rw [hz,add_zero]

theorem polynomial_prefix_zero_mul (a b : Polynomial F₂) (n : Nat)
    (h : ∀ i ≤ n, b.coeff i = 0) : (a*b).coeff n = 0 := by
  rw [mul_comm,polynomial_coeff_cauchy]
  exact cauchy_prefix_zero b.coeff a.coeff n h

/-- The norm author's mismatch transfer is now genuinely finite: for
any supplied finite source z (zero constant coefficient), and any
literal coefficient polynomials a,b, one nonzero coefficient of the
actual norm forces a nonzero coefficient of a+b*U through that index.
U is the explicitly computed finite AS root; no root is assumed. -/
theorem prefixRoot_norm_mismatch (a b z : Polynomial F₂)
    (hz : z.coeff 0 = 0) (N n : Nat) (hn : n ≤ N)
    (h : (a^2+a*b+b^2*z^3).coeff n ≠ 0) :
    ∃ i ≤ n, (a+b*prefixRoot z N).coeff i ≠ 0 := by
  let u := prefixRoot z N
  have he : (b^2*(u^2+u-z^3)).coeff n = 0 := by
    apply polynomial_prefix_zero_mul
    intro i hi
    exact prefixRoot_residual z hz N i (le_trans hi hn)
  have hp := congrArg (fun P : Polynomial F₂ => P.coeff n)
    (norm_with_residual a b u z)
  change ((a+b*u)*(a+b*(u+1))).coeff n =
    ((a^2+a*b+b^2*z^3)+b^2*(u^2+u-z^3)).coeff n at hp
  rw [coeff_add,he,add_zero] at hp
  rw [polynomial_coeff_cauchy] at hp
  apply cauchy_mismatch (a+b*u).coeff (a+b*(u+1)).coeff n
  rw [hp]
  exact h

end ATG.PaperIVSeries1077
