import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! Paper IV / E1005 finite algebraic coefficient kernels.
The dyadic Artin–Schreier root is computed by descending the supplied index,
rather than supplying its coefficients as hypotheses. The product mismatch
principle uses actual finite Cauchy convolution. No compactness, model cut,
coefficient efficiency claim, norm nonvanishing, or independence theorem is
imported as a premise. -/

namespace ATG.PaperIVSeries1077

abbrev F₂ := ZMod 2

/-- The constant-zero dyadic root of the positive-order source f, coefficient
by coefficient. This is the finite recurrence u_n=f_n+u_(n/2) for even n>0,
and u_n=f_n for odd n. -/
def rootCoeff (f : Nat → F₂) (n : Nat) : F₂ :=
  if n = 0 then 0
  else if n % 2 = 0 then f n + rootCoeff f (n / 2)
  else f n
termination_by n
decreasing_by omega

/-- Frobenius coefficient dilation, on actual index data. -/
def squareDilation (u : Nat → F₂) (n : Nat) : F₂ :=
  if n % 2 = 0 then u (n / 2) else 0

theorem rootCoeff_zero (f : Nat → F₂) : rootCoeff f 0 = 0 := by
  rw [rootCoeff]
  simp

theorem rootCoeff_equation (f : Nat → F₂) (hf : f 0 = 0) (n : Nat) :
    squareDilation (rootCoeff f) n + rootCoeff f n = f n := by
  by_cases h0 : n = 0
  · subst n
    simp [squareDilation, rootCoeff_zero, hf]
  · rw [rootCoeff]
    by_cases h2 : n % 2 = 0
    · simp only [squareDilation, h2, if_true, h0, if_false]
      have hz : rootCoeff f (n / 2) + rootCoeff f (n / 2) = 0 := by
        rw [← two_mul]
        rw [CharP.ofNat_eq_zero F₂ 2, zero_mul]
      calc
        _ = f n + (rootCoeff f (n / 2) + rootCoeff f (n / 2)) := by ring
        _ = f n := by rw [hz, add_zero]
    · simp [squareDilation, h2, h0]

/-- The explicit root respects finite prefix equality, including n=0. -/
theorem rootCoeff_prefix (f g : Nat → F₂) (n : Nat)
    (h : ∀ i ≤ n, f i = g i) : rootCoeff f n = rootCoeff g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst n; simp [rootCoeff_zero]
    · rw [rootCoeff.eq_1 f n, rootCoeff.eq_1 g n]
      simp only [h0, if_false]
      by_cases h2 : n % 2 = 0
      · simp only [h2, if_true]
        rw [h n (le_refl n), ih (n / 2) (by omega)]
        exact fun i hi => h i (by omega)
      · simp [h2, h n (le_refl n)]

/-- Uniqueness holds at every ordinary finite coefficient, not just for
syntactically chosen roots. -/
theorem rootCoeff_unique (f u : Nat → F₂) (hf : f 0 = 0)
    (hu0 : u 0 = 0) (hu : ∀ n, squareDilation u n + u n = f n) :
    ∀ n, u n = rootCoeff f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst n; simpa [rootCoeff_zero] using hu0
    · have hh := hu n
      have hr := rootCoeff_equation f hf n
      by_cases h2 : n % 2 = 0
      · simp only [squareDilation, h2, if_true] at hh hr
        rw [ih (n / 2) (by omega)] at hh
        exact add_left_cancel (hh.trans hr.symm)
      · simp [squareDilation, h2] at hh hr
        exact hh.trans hr.symm

/-- Actual finite Cauchy convolution, no abstract multiplication oracle. -/
def cauchy {K : Type*} [Semiring K] (a b : Nat → K) (n : Nat) : K :=
  ∑ i ∈ Finset.range (n+1), a i * b (n-i)

theorem cauchy_prefix_zero {K : Type*} [Semiring K] (a b : Nat → K)
    (n : Nat) (h : ∀ i ≤ n, a i = 0) : cauchy a b n = 0 := by
  unfold cauchy
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i (by have := Finset.mem_range.mp hi; omega), zero_mul]

theorem cauchy_prefix_congr {K : Type*} [Semiring K]
    (a a' b b' : Nat → K) (n : Nat)
    (ha : ∀ i ≤ n, a i = a' i) (hb : ∀ i ≤ n, b i = b' i) :
    cauchy a b n = cauchy a' b' n := by
  unfold cauchy
  apply Finset.sum_congr rfl
  intro i hi
  rw [ha i (by have := Finset.mem_range.mp hi; omega), hb (n-i) (Nat.sub_le _ _)]

/-- If an actual finite product coefficient is nonzero, an actual factor
coefficient is nonzero at no larger index. This is the mismatch transfer
step of the norm proof. -/
theorem cauchy_mismatch {K : Type*} [Semiring K] (a b : Nat → K)
    (n : Nat) (h : cauchy a b n ≠ 0) : ∃ i ≤ n, a i ≠ 0 := by
  by_contra hneg
  apply h
  apply cauchy_prefix_zero
  intro i hi
  by_contra hne
  exact hneg ⟨i,hi,hne⟩

/-- A symmetric coefficient segment. End terms cancel in characteristic 2. -/
def squareSegment (a : Nat → F₂) (l n : Nat) : F₂ :=
  ∑ i ∈ Finset.range (n+1), a (l+i) * a (l+(n-i))

theorem squareSegment_strip (a : Nat → F₂) (l n : Nat) :
    squareSegment a l (n+2) = squareSegment a (l+1) n := by
  unfold squareSegment
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hm :
      (∑ i ∈ Finset.range (n+1),
        a (l+(i+1)) * a (l+(n+2-(i+1)))) =
      ∑ i ∈ Finset.range (n+1), a (l+1+i) * a (l+1+(n-i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp hi
    congr 1
    · congr 1; omega
    · congr 1; omega
  rw [hm]
  have hz : a l * a (l+(n+2)) + a (l+(n+2)) * a l = 0 := by
    rw [mul_comm (a (l+(n+2))) (a l), ← two_mul]
    rw [CharP.ofNat_eq_zero F₂ 2, zero_mul]
  simp only [Nat.add_zero, Nat.sub_self, Nat.sub_zero]
  calc
    _ = (∑ i ∈ Finset.range (n+1), a (l+1+i) * a (l+1+(n-i))) +
         (a l * a (l+(n+2)) + a (l+(n+2)) * a l) := by ring
    _ = _ := by rw [hz, add_zero]

theorem squareSegment_exact (a : Nat → F₂) (l n : Nat) :
    squareSegment a l n = if n % 2 = 0 then a (l+n/2) * a (l+n/2) else 0 := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    rcases n with _ | n
    · simp [squareSegment]
    rcases n with _ | n
    · unfold squareSegment
      norm_num [Finset.sum_range_succ]
      rw [mul_comm (a (l+1)) (a l), ← two_mul]
      rw [CharP.ofNat_eq_zero F₂ 2, zero_mul]
    rw [squareSegment_strip, ih n (by omega) (l+1)]
    have he : (n+2)%2 = n%2 := by omega
    have hmid : l+1+n/2 = l+(n+2)/2 := by omega
    rw [he, hmid]

theorem cauchy_square_frobenius (a : Nat → F₂) (n : Nat) :
    cauchy a a n = squareDilation a n := by
  have h : cauchy a a n = squareSegment a 0 n := by
    simp [cauchy,squareSegment]
  rw [h,squareSegment_exact]
  unfold squareDilation
  simp only [Nat.zero_add]
  by_cases hm : n%2=0
  · simp only [hm,if_true]
    have hsq : ∀ x : F₂, x*x=x := by decide
    exact hsq _
  · simp [hm]

/-- The root satisfies the equation using the genuine square Cauchy
convolution, rather than assuming Frobenius as a black box. -/
theorem rootCoeff_actual_square (f : Nat → F₂) (hf : f 0 = 0) (n : Nat) :
    cauchy (rootCoeff f) (rootCoeff f) n + rootCoeff f n = f n := by
  rw [cauchy_square_frobenius]
  exact rootCoeff_equation f hf n

/-- Explicit degree-two norm identity, valid in any commutative ring,
under exactly the Artin–Schreier equation and characteristic-two premise.
The product is the coefficient of the field norm in the finite extension. -/
theorem norm_identity {R : Type*} [CommRing R] [CharP R 2]
    (a b u z : R) (h : u^2 + u = z^3) :
    (a+b*u)*(a+b*(u+1)) = a^2+a*b+b^2*z^3 := by
  calc
    _ = a^2+a*b+b^2*(u^2+u)+(a*b*u+a*b*u) := by ring
    _ = a^2+a*b+b^2*z^3 := by
      have hz : a*b*u+a*b*u = 0 := by
        rw [← two_mul]
        rw [CharP.ofNat_eq_zero R 2, zero_mul]
      rw [h, hz, add_zero]

/-- Translation by an actual retained polynomial is equivalent to subtracting
that polynomial and checking the Artin–Schreier equation. -/
theorem translated_equation {R : Type*} [CommRing R]
    (a u z t : R) (ht : t = a+u) :
    (t-a)^2+(t-a)=z^3 ↔ u^2+u=z^3 := by
  subst t
  have hh : a+u-a = u := by ring
  rw [hh]

end ATG.PaperIVSeries1077
