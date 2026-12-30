import Std
namespace FourierKernel2591

/-- Integer-scaled absolute Walsh tail bound. -/
def weighted (xs : List (Int × Int)) : Int :=
  (xs.map (fun p : Int × Int => p.1*p.2)).sum
def mass (xs : List (Int × Int)) : Nat :=
  (xs.map (fun p : Int × Int => p.1.natAbs)).sum

theorem weighted_tail (xs : List (Int × Int)) (e : Nat)
    (h : ∀ p ∈ xs, p.2.natAbs ≤ e) :
    (weighted xs).natAbs ≤ mass xs * e := by
  induction xs with
  | nil => simp [weighted, mass]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun p hp => h p (by simp [hp]))
    simp only [weighted, mass, List.map_cons, List.sum_cons] at *
    calc
      (x.1 * x.2 + (xs.map fun p : Int × Int => p.1*p.2).sum).natAbs
          ≤ (x.1*x.2).natAbs + ((xs.map fun p : Int × Int => p.1*p.2).sum).natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ x.1.natAbs*e + (xs.map fun p : Int × Int => p.1.natAbs).sum*e := by
        rw [Int.natAbs_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) ht
      _ = (x.1.natAbs + (xs.map fun p : Int × Int => p.1.natAbs).sum)*e := by
        rw [Nat.add_mul]

/-- Scaled hit follows from a positive uniform mean exceeding the
spectral error budget. The actual Fourier expansion is external. -/
theorem positive_margin (uniform observed error : Nat)
    (h : uniform≤observed+error) (gap : error<uniform) : 0<observed := by omega

/-- Scaled L1 norm for an affine equality is one (denominator 2). -/
theorem affine_indicator_norm (sgn : Int) (hs : sgn=1 ∨ sgn=(-1)) :
    (1:Int).natAbs+sgn.natAbs=2 := by
  cases hs with
  | inl h => rw [h]; decide
  | inr h => rw [h]; decide

/-- Clause indicator is 1 minus product of literal failure indicators;
triangle bound is at most 2 for each normalized clause. -/
theorem clause_norm_bound (denom failNorm constNorm : Nat)
    (h1 : failNorm≤denom) (h2 : constNorm≤denom) :
    failNorm+constNorm≤2*denom := by omega

/-- Polar-rank exponent bound adds across products; actual Fourier
submultiplicativity is the elementary external convolution theorem. -/
theorem combined_rank_cost (a b c d : Nat)
    (ha : a≤2^c) (hb : b≤2^d) :
    a*b≤2^(c+d) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

#print axioms weighted_tail
#print axioms positive_margin
#print axioms affine_indicator_norm
#print axioms clause_norm_bound
#print axioms combined_rank_cost
end FourierKernel2591
