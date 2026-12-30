import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Hybrid2751

/-- Each pair of distinct adjacent hybrids has bounded signed difference.
No identical-distribution assumption is required. -/
theorem telescoping (p : Nat → ℝ) (eps : ℝ) (h : ∀ i, p (i+1) - p i ≤ eps) :
    ∀ n, p n - p 0 ≤ (n : ℝ) * eps := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := h n
    push_cast
    linarith

theorem hybrid_absolute (p : Nat → ℝ) (eps : ℝ)
    (h : ∀ i, |p (i+1) - p i| ≤ eps) (n : Nat) :
    |p n - p 0| ≤ (n : ℝ) * eps := by
  apply abs_le.mpr
  constructor
  · have hr := telescoping (fun i => -p i) eps (fun i => by
      have hi := (abs_le.mp (h i)).1
      linarith) n
    linarith
  · exact telescoping p eps (fun i => (abs_le.mp (h i)).2) n

/-- For integer count x, first and second factorial moments lower bound
mass of exactly one. The pointwise subtraction is in ℤ. -/
theorem exact_one_pointwise (x : Nat) :
    (x : Int) - (x : Int)*((x : Int)-1) ≤ if x=1 then 1 else 0 := by
  by_cases hx : x=1
  · subst x; decide
  · simp only [hx, if_false]
    by_cases hz : x=0
    · subst x; decide
    · have h2 : (2 : Int) ≤ x := by omega
      nlinarith [mul_nonneg (show 0 ≤ (x:Int) by exact Int.natCast_nonneg x) (show 0 ≤ (x:Int)-2 by omega)]

theorem unique_good_bound (mu p q : ℝ)
    (lo : (1/8 : ℝ) ≤ mu) (hi : mu ≤ 1/4)
    (one : mu - mu*mu ≤ p) (bad : q ≤ (1/4096 : ℝ)) :
    (1/16 : ℝ) ≤ p-q := by
  have h := mul_nonneg (show 0 ≤ mu by linarith) (show 0 ≤ 1/4-mu by linarith)
  nlinarith

/-- Actual inversion correctness checks a seed; mere prediction is not
claimed to produce a witness on arbitrary corrupted responses. -/
theorem bit_reconstruct {n : Nat} (candidate seed : Fin n → Bool)
    (good : ∀ i, candidate i = seed i) : candidate = seed := funext good

theorem exact_range_separation {S Y : Type} [Fintype S] [Fintype Y] [DecidableEq Y]
    (f : S → Y) (A : Finset Y)
    (cap : 2*Fintype.card S ≤ Fintype.card Y)
    (exactA : ∀ y, y ∈ A ↔ ¬ ∃ x, f x = y) :
    (∀ s, f s ∉ A) ∧ Fintype.card Y ≤ 2*A.card := by
  classical
  constructor
  · intro s ha
    exact (exactA _).1 ha ⟨s,rfl⟩
  · let R := (Finset.univ : Finset S).image f
    have he : A = Finset.univ \ R := by
      ext y
      simp [R, exactA]
    have hr : R.card ≤ Fintype.card S := by
      dsimp [R]
      simpa using (Finset.card_image_le (s := (Finset.univ : Finset S)) (f := f))
    rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega

#print axioms telescoping
#print axioms hybrid_absolute
#print axioms exact_one_pointwise
#print axioms unique_good_bound
#print axioms bit_reconstruct
#print axioms exact_range_separation
end Hybrid2751
