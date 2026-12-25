import PaperIVSeries1078Horizon
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.GCongr

/-! Actual decimal-style rational schedules and their real supremum.
The next rational update is exact; no tail estimate is assumed. -/
namespace ATG.PaperIVSeries1078

/-- A lower-rational sequence with literal numerator/denominator data.
The real slope is constructed as a supremum, never supplied as a premise. -/
structure Schedule where
  p : Nat → Nat
  q : Nat → Nat
  positive : ∀ j, 0 < q j
  step : ∀ j, ∃ k : Nat, 4 ≤ k ∧
    q (j+1) = q j*k ∧ p (j+1) = p j*k+1

namespace Schedule

noncomputable def approx (s : Schedule) (j : Nat) : ℝ :=
  (s.p j : ℝ)/(s.q j : ℝ)

theorem q_grows (s : Schedule) (j : Nat) : 4*s.q j ≤ s.q (j+1) := by
  obtain ⟨k,hk,hq,hp⟩ := s.step j
  rw [hq,mul_comm 4]
  exact Nat.mul_le_mul_left _ hk

theorem approx_step (s : Schedule) (j : Nat) :
    s.approx (j+1) = s.approx j + 1/(s.q (j+1):ℝ) := by
  obtain ⟨k,hk,hq,hp⟩ := s.step j
  unfold approx
  rw [hq,hp,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_mul]
  have hq0 : (s.q j:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (s.positive j))
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp

theorem approx_mono (s : Schedule) : Monotone s.approx := by
  apply monotone_nat_of_le_succ
  intro j
  rw [approx_step]
  have hpos : 0 < (s.q (j+1):ℝ) := by exact_mod_cast s.positive (j+1)
  linarith [one_div_pos.mpr hpos]

/-- A sharper finite upper envelope than 2/q_{j+1}. -/
noncomputable def upper (s : Schedule) (j : Nat) : ℝ :=
  s.approx j + (3/2)/(s.q (j+1):ℝ)

theorem upper_antitone (s : Schedule) : Antitone s.upper := by
  apply antitone_nat_of_succ_le
  intro j
  have hq1 : 0 < (s.q (j+1):ℝ) := by exact_mod_cast s.positive (j+1)
  have hq2 : 0 < (s.q (j+1+1):ℝ) := by exact_mod_cast s.positive (j+1+1)
  have hg : 4*(s.q (j+1):ℝ) ≤ (s.q (j+1+1):ℝ) := by exact_mod_cast s.q_grows (j+1)
  have hfrac : (3/2:ℝ)/(s.q (j+1+1):ℝ) ≤ (1/2:ℝ)/(s.q (j+1):ℝ) := by
    apply (div_le_div_iff₀ hq2 hq1).mpr
    linarith
  unfold upper
  rw [approx_step]
  have hid : (1:ℝ)/(s.q (j+1):ℝ)+(1/2:ℝ)/(s.q (j+1):ℝ) =
      (3/2:ℝ)/(s.q (j+1):ℝ) := by ring
  linarith

theorem approx_le_upper (s : Schedule) (j : Nat) : s.approx j ≤ s.upper j := by
  unfold upper
  have hq : 0 < (s.q (j+1):ℝ) := by exact_mod_cast s.positive (j+1)
  have hm : 0 ≤ (3/2:ℝ)/(s.q (j+1):ℝ) := by positivity
  linarith

/-- Every finite approximation lies beneath every fixed upper envelope. -/
theorem finite_envelope (s : Schedule) (j k : Nat) : s.approx k ≤ s.upper j := by
  by_cases h : k ≤ j
  · exact le_trans (s.approx_mono h) (s.approx_le_upper j)
  · exact le_trans (s.approx_le_upper k) (s.upper_antitone (by omega : j≤k))

noncomputable def slope (s : Schedule) : ℝ := sSup (Set.range s.approx)

theorem range_bounded (s : Schedule) : BddAbove (Set.range s.approx) := by
  use s.upper 0
  rintro x ⟨j,rfl⟩
  exact s.finite_envelope 0 j

theorem approx_le_slope (s : Schedule) (j : Nat) : s.approx j ≤ s.slope :=
  le_csSup s.range_bounded ⟨j,rfl⟩

theorem slope_le_upper (s : Schedule) (j : Nat) : s.slope ≤ s.upper j := by
  unfold slope
  apply csSup_le
  · exact ⟨s.approx 0,⟨0,rfl⟩⟩
  · rintro x ⟨k,rfl⟩
    exact s.finite_envelope j k

/-- Genuine strictly positive tail <2/q_{j+1} for the constructed slope. -/
theorem slope_tail (s : Schedule) (j : Nat) :
    0 < s.slope - s.approx j ∧
    s.slope - s.approx j < 2/(s.q (j+1):ℝ) := by
  have hq : 0 < (s.q (j+1):ℝ) := by exact_mod_cast s.positive (j+1)
  constructor
  · have hn := s.approx_le_slope (j+1)
    rw [approx_step] at hn
    linarith [one_div_pos.mpr hq]
  · have hbound := s.slope_le_upper j
    unfold upper at hbound
    have hfrac : (3/2:ℝ)/(s.q (j+1):ℝ) < 2/(s.q (j+1):ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hq
    linarith

/-- Actual constructed slope, exact floor agreement in its explicit
integer horizon, with no assumed analytic tail hypothesis. -/
theorem slope_exact_horizon (s : Schedule) (j : Nat) :
    ∀ n ≤ s.q (j+1)/(4*s.q j)-1,
      mechanicalWord s.slope n = ATG.PaperIVSeries1077.ratWord (s.p j) (s.q j) n := by
  apply mechanicalWord_exact_cutoff (s.p j) (s.q j) (s.q (j+1))
    s.slope (s.positive j) (s.q_grows j)
  · exact s.approx_le_slope j
  · exact (s.slope_tail j).2

end Schedule

/-- Actual classical Liouville decimal numerator/denominator recursion,
j=0 corresponds to the first denominator 10^{1!}. -/
def classicalPair : Nat → Nat × Nat
  | 0 => (1,10)
  | j+1 =>
      let a := classicalPair j
      let k := a.2^(j+1)
      (a.1*k+1,a.2*k)

theorem classical_den_ge_ten (j : Nat) : 10 ≤ (classicalPair j).2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 10 ≤ (classicalPair j).2 * (classicalPair j).2^(j+1)
    have hk : 1 ≤ (classicalPair j).2 ^ (j+1) := Nat.pos_of_ne_zero
      (pow_ne_zero _ (by omega))
    exact le_trans ih (Nat.le_mul_of_pos_right _ hk)

/-- The classical literal pair satisfies the abstract schedule, so all
real and finite horizon assertions above apply to the actual sequence. -/
def classicalSchedule : Schedule where
  p := fun j => (classicalPair j).1
  q := fun j => (classicalPair j).2
  positive := fun j => lt_of_lt_of_le (by decide) (classical_den_ge_ten j)
  step := by
    intro j
    refine ⟨(classicalPair j).2^(j+1), ?_,rfl,rfl⟩
    have hq : 10 ≤ (classicalPair j).2 := classical_den_ge_ten j
    have hp : (classicalPair j).2 ≤ (classicalPair j).2^(j+1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
    omega

theorem classical_exact_horizon (j : Nat) :
    ∀ n ≤ (classicalPair (j+1)).2/(4*(classicalPair j).2)-1,
      mechanicalWord classicalSchedule.slope n =
        ATG.PaperIVSeries1077.ratWord (classicalPair j).1 (classicalPair j).2 n :=
  classicalSchedule.slope_exact_horizon j

end ATG.PaperIVSeries1078
