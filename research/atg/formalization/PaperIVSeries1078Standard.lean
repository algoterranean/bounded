import PaperIVSeries1078Ultra
import Mathlib.Data.Nat.Factorial.Basic

namespace ATG.PaperIVSeries1078
open ATG.PaperIVSeries1077

namespace Schedule

theorem slope_pos (s : Schedule) : 0 < s.slope := by
  have hnonneg : 0 ≤ s.approx 0 := by unfold approx; positivity
  linarith [s.slope_tail 0]

/-- A nonnegative rational cannot equal the constructed slope once the
literal next denominator is arbitrarily larger than the old one.
This is the exact rational-denominator contradiction, independent of
reducedness or transcendence results. -/
theorem slope_ne_rational (s : Schedule)
    (hfast : ∀ d : Nat, ∃ j : Nat, 2*d*s.q j ≤ s.q (j+1))
    (r d : Nat) (hd : 0 < d) : s.slope ≠ (r:ℝ)/(d:ℝ) := by
  intro heq
  obtain ⟨j,hj⟩ := hfast d
  have hdF : 0 < (d:ℝ) := by exact_mod_cast hd
  have hqF : 0 < (s.q j:ℝ) := by exact_mod_cast s.positive j
  have hQF : 0 < (s.q (j+1):ℝ) := by exact_mod_cast s.positive (j+1)
  have htail := s.slope_tail j
  rw [heq,approx] at htail
  have hcross : (s.p j:ℝ)*(d:ℝ) < (r:ℝ)*(s.q j:ℝ) :=
    (div_lt_div_iff₀ hqF hdF).mp (sub_pos.mp htail.1)
  have hcrossN : s.p j*d < r*s.q j := by exact_mod_cast hcross
  have hcrossN' : s.p j*d+1 ≤ r*s.q j := by omega
  have hcrossF : (s.p j:ℝ)*(d:ℝ)+1 ≤ (r:ℝ)*(s.q j:ℝ) := by exact_mod_cast hcrossN'
  have hdecomp :
      (r:ℝ)/(d:ℝ)-(s.p j:ℝ)/(s.q j:ℝ) =
      ((r:ℝ)*(s.q j:ℝ)-(s.p j:ℝ)*(d:ℝ))/((d:ℝ)*(s.q j:ℝ)) := by
    field_simp
  have hlow : 1/((d:ℝ)*(s.q j:ℝ)) ≤ (r:ℝ)/(d:ℝ)-(s.p j:ℝ)/(s.q j:ℝ) := by
    rw [hdecomp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hfastF : 2*(d:ℝ)*(s.q j:ℝ) ≤ (s.q (j+1):ℝ) := by exact_mod_cast hj
  have hupper : 2/(s.q (j+1):ℝ) ≤ 1/((d:ℝ)*(s.q j:ℝ)) := by
    apply (div_le_div_iff₀ hQF (mul_pos hdF hqF)).mpr
    linarith
  linarith [le_trans hupper hlow]

/-- For the decimal schedules initialized at 1/10, the constructed
slope lies strictly between zero and one. -/
theorem slope_lt_one (s : Schedule) (hp : s.p 0 = 1) (hq : s.q 0 = 10) :
    s.slope < 1 := by
  have h := s.slope_le_upper 0
  have hg := s.q_grows 0
  rw [hq] at hg
  have hgF : (40:ℝ) ≤ (s.q 1:ℝ) := by exact_mod_cast hg
  have hqF : 0 < (s.q 1:ℝ) := by exact_mod_cast s.positive 1
  have hfrac : (3/2:ℝ)/(s.q 1:ℝ) ≤ 3/80 := by
    apply (div_le_iff₀ hqF).mpr
    linarith
  unfold upper approx at h
  rw [hp,hq] at h
  norm_num at h
  linarith

end Schedule

theorem classical_den_factorial (j : Nat) :
    (classicalPair j).2 = 10^(Nat.factorial (j+1)) := by
  induction j with
  | zero => decide
  | succ j ih =>
    change (classicalPair j).2 * (classicalPair j).2^(j+1) = 10^(Nat.factorial (j+1+1))
    rw [← pow_succ',ih,← pow_mul,Nat.factorial_succ (j+1),mul_comm]

theorem classical_fast (d : Nat) :
    ∃ j, 2*d*classicalSchedule.q j ≤ classicalSchedule.q (j+1) := by
  use 2*d
  change 2*d*(classicalPair (2*d)).2 ≤
    (classicalPair (2*d)).2*(classicalPair (2*d)).2^(2*d+1)
  have hq := classical_den_ge_ten (2*d)
  have hk : 2*d+1 < (classicalPair (2*d)).2^(2*d+1) :=
    Nat.lt_pow_self (by omega)
  rw [mul_comm (2*d)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem ultra_fast (d : Nat) :
    ∃ j, 2*d*ultraSchedule.q j ≤ ultraSchedule.q (j+1) := by
  let j := 2*d+1
  use j
  change 2*d*ultraDen j ≤ ultraDen (j+1)
  have hjstage : j = 2*d+1 := rfl
  have hjexp := ultra_exp_ge_stage j
  have he : 2 ≤ ultraExp j := by omega
  have h := ultra_next_exp_bound j 1 he
  simp only [pow_one] at h
  have hu : ultraExp j < ultraDen j := Nat.lt_pow_self (by decide : 1 < 10)
  have hden : 2*d ≤ ultraDen j := by omega
  have hpow : ultraDen j ≤ 10^(ultraExp (j+1)-ultraExp j) := by
    change 10^(ultraExp j) ≤ _
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [ultra_den_step j,mul_comm (2*d)]
  exact Nat.mul_le_mul_left _ (le_trans hden hpow)

theorem classical_slope_ne_rational (r d : Nat) (hd : 0 < d) :
    classicalSchedule.slope ≠ (r:ℝ)/(d:ℝ) :=
  classicalSchedule.slope_ne_rational classical_fast r d hd

theorem ultra_slope_ne_rational (r d : Nat) (hd : 0 < d) :
    ultraSchedule.slope ≠ (r:ℝ)/(d:ℝ) :=
  ultraSchedule.slope_ne_rational ultra_fast r d hd

/-- Joint opposite-model finite core for the actual ultra slope. For
every fixed exponent c and stage j≥c, no selected square Hankel block
of dimension q+1 can have a left inverse when its actual indices lie
inside the binary horizon. No horizon agreement premise remains. -/
theorem ultra_binary_hankel_no_inverse (j c : Nat) (hj : c ≤ j)
    (r z : Fin (ultraDen j+1) → Nat)
    (hi : ∀ i k, r i+z k ≤ 2^(ultraDen j^c))
    (K : Matrix (Fin (ultraDen j+1)) (Fin (ultraDen j+1)) F₂) :
    K*(Matrix.of fun i k =>
      ((mechanicalWord ultraSchedule.slope (r i+z k)):F₂) :
      Matrix (Fin (ultraDen j+1)) (Fin (ultraDen j+1)) F₂) ≠ 1 := by
  apply rational_horizon_no_inverse (ultraNum j) (ultraDen j)
    (2^(ultraDen j^c)) (ultra_den_pos j) (fun n => (mechanicalWord ultraSchedule.slope n:F₂)) _ r z hi K
  intro n hn
  change (mechanicalWord ultraSchedule.slope n:F₂) = _
  rw [ultra_binary_agreement j c hj n hn]

/-- Actual dense representation dimension q plus full polynomial code
bound L+2≤q^d implies the same obstruction even for all indices of
binary length at most (L+2)^C (numeric bound 2^((L+2)^C)).
No sparse-code cost model is assumed. -/
theorem ultra_dense_binary_hankel_no_inverse
    (j d C L : Nat) (hj : d*C ≤ j) (hsize : L+2 ≤ ultraDen j^d)
    (r z : Fin (ultraDen j+1) → Nat)
    (hi : ∀ i k, r i+z k ≤ 2^((L+2)^C))
    (K : Matrix (Fin (ultraDen j+1)) (Fin (ultraDen j+1)) F₂) :
    K*(Matrix.of fun i k =>
      ((mechanicalWord ultraSchedule.slope (r i+z k)):F₂) :
      Matrix (Fin (ultraDen j+1)) (Fin (ultraDen j+1)) F₂) ≠ 1 := by
  apply ultra_binary_hankel_no_inverse j (d*C) hj r z _ K
  intro i k
  have hpow : (L+2)^C ≤ ultraDen j^(d*C) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hsize C
  exact le_trans (hi i k) (Nat.pow_le_pow_right (by decide) hpow)

end ATG.PaperIVSeries1078
