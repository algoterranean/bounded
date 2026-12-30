import Std

namespace GapTranscript2902

/-- Scale by a common denominator t (exact counts and rational approximants). -/
theorem approximate_threshold (p q t : Nat)
    (h : 2*t ≤ 3*q) (err : 24*q ≤ 24*p + t) : 5*t ≤ 8*p := by
  omega

theorem dishonest_below_threshold (p q t : Nat)
    (h : 24*p ≤ t) (err : 24*q ≤ 24*p + t) : 12*q ≤ t := by
  omega

theorem native_dishonest_below_threshold (p q t : Nat)
    (h : 6*p ≤ t) (err : 24*q ≤ 24*p + t) : 24*q ≤ 5*t := by
  omega

theorem native_majority_gap_bad (p x t : Nat) (hp : 6*p ≤ t)
    (hx : t ≤ 2*x) : t + 8*p ≤ 8*x := by
  omega

theorem honest_admissible (q t : Nat) (err : 23*t ≤ 24*q) : 2*t ≤ 3*q := by
  omega

theorem majority_gap_good (p x t : Nat) (hp : 5*t ≤ 8*p)
    (hx : 2*x ≤ t) : t + 8*x ≤ 8*p := by
  omega

theorem majority_gap_bad (p x t : Nat) (hp : 24*p ≤ t)
    (hx : t ≤ 2*x) : t + 8*p ≤ 8*x := by
  omega

/-- Fixed scaled error budget: Chebyshev's bound 16/K, multiplied by q tests. -/
theorem completeness_budget (q K : Nat) (h : K = 96 * (q + 1)) :
    6 * (16 * q) ≤ K := by omega

theorem soundness_budget (q K : Nat) (h : K = 96 * (q + 1)) :
    6 * 16 ≤ K := by omega

/-- A reply transcript is exact when each answer is computed for the actual
query state reached by all preceding replies. -/
def Exact {S A : Type} (step : S → A → S) (ans : S → A)
    (s : S) : List A → Prop
  | [] => True
  | a::xs => a = ans s ∧ Exact step ans (step s a) xs

theorem transcript_exact {S A : Type}
    (step : S → A → S) (ans : S → A) :
    ∀ (s : S) (xs ys : List A),
      xs.length = ys.length →
      Exact step ans s xs → Exact step ans s ys → xs = ys := by
  intro s xs
  induction xs generalizing s with
  | nil =>
    intro ys hl _ _
    cases ys <;> simp_all
  | cons a xs ih =>
    intro ys hl hx hy
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have hx' := (show a = ans s ∧ Exact step ans (step s a) xs from hx)
      have hy' := (show b = ans s ∧ Exact step ans (step s b) ys from hy)
      have hab : a = b := hx'.1.trans hy'.1.symm
      subst b
      exact congrArg (List.cons a) (ih (step s a) ys (by simpa using hl) hx'.2 hy'.2)

#print axioms approximate_threshold
#print axioms dishonest_below_threshold
#print axioms native_dishonest_below_threshold
#print axioms native_majority_gap_bad
#print axioms honest_admissible
#print axioms majority_gap_good
#print axioms majority_gap_bad
#print axioms completeness_budget
#print axioms soundness_budget
#print axioms transcript_exact
end GapTranscript2902
