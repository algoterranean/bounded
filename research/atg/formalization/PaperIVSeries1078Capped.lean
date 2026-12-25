import PaperIVSeries1078Aperiodic
import Mathlib.Data.Nat.Size

/-! Genuine capped binary exponentiation for E945's ultra comparator.
The recursion never materializes an uncapped huge power. -/
namespace ATG.PaperIVSeries1078

def capMul (C a b : Nat) : Nat := min C (a*b)

theorem capMul_min (C a b : Nat) :
    capMul C (min C a) (min C b) = min C (a*b) := by
  unfold capMul
  by_cases hC : C = 0
  · simp [hC]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases h1 : a≤C <;> by_cases h2 : b≤C
  · rw [min_eq_right h1,min_eq_right h2]
  · rw [min_eq_right h1,min_eq_left (by omega : C≤b),min_eq_left]
    · rw [min_eq_left]
      exact le_trans (by calc C ≤ a*C := Nat.le_mul_of_pos_left _ (by omega))
        (Nat.mul_le_mul_left _ (by omega))
    · exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [min_eq_left (by omega : C≤a),min_eq_right h2,min_eq_left]
    · rw [min_eq_left]
      exact le_trans (Nat.le_mul_of_pos_right C (by omega))
        (Nat.mul_le_mul_right _ (by omega))
    · exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [min_eq_left (by omega : C≤a),min_eq_left (by omega : C≤b),min_eq_left]
    · rw [min_eq_left]
      exact le_trans (show C ≤ C*C from Nat.le_mul_of_pos_right C (by omega))
        (Nat.mul_le_mul (by omega) (by omega))
    · exact Nat.le_mul_of_pos_right _ (by omega)

/-- Exponentiation by repeated squaring, with capped intermediate
products. Recursion follows the binary exponent (halving each step). -/
def capPow (C b e : Nat) : Nat :=
  if e=0 then min C 1 else
    let x := capPow C b (e/2)
    let y := capMul C x x
    if e%2=0 then y else capMul C y (min C b)
termination_by e
decreasing_by omega

theorem capPow_exact (C b e : Nat) : capPow C b e = min C (b^e) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases h0 : e=0
    · subst e; rw [capPow]; simp
    · rw [capPow]
      simp only [h0,if_false]
      rw [ih (e/2) (by omega),capMul_min]
      by_cases hm : e%2=0
      · simp only [hm,if_true]
        have he : e/2+e/2=e := by omega
        rw [← pow_add,he]
      · simp only [hm,if_false]
        rw [capMul_min,← pow_add,← pow_succ]
        congr 2
        omega

theorem capPow_bounded (C b e : Nat) : capPow C b e ≤ C := by
  rw [capPow_exact]
  exact min_le_left _ _

/-- Once the inner exponent saturates, the outer decimal power has
already saturated too. The second exponent uses only a bounded integer. -/
theorem capPow_decimal_exp_cap (C e : Nat) :
    capPow C 10 (min C e) = min C (10^e) := by
  rw [capPow_exact]
  by_cases h : e≤C
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega : C≤e)]
    have hC : C ≤ 10^C := Nat.le_of_lt (Nat.lt_pow_self (by decide))
    have he : 10^C ≤ 10^e := Nat.pow_le_pow_right (by decide) (by omega)
    rw [min_eq_left hC,min_eq_left (le_trans hC he)]

/-- Actual ultra next-denominator threshold comparator. It only computes
two capped decimal powers and exactly determines whether the true
huge next denominator exceeds the supplied finite threshold B. -/
def ultraExceeds (q B : Nat) : Bool :=
  let C := B+1
  let x := capPow C 10 q
  capPow C 10 x == C

theorem ultraExceeds_exact (q B : Nat) :
    ultraExceeds q B = true ↔ B < 10^(10^q) := by
  unfold ultraExceeds
  simp only [capPow_exact (B+1) 10 q,capPow_decimal_exp_cap,beq_iff_eq]
  omega

/-- If the next denominator comparison fails and the denominators
grow at least quadratically, materializing that next denominator costs
only polynomially bounded numeric size in the input n. -/
theorem failed_comparison_materialized_bound (n q Q : Nat)
    (hq : 0 < q) (hg : q*q ≤ Q) (hfail : Q ≤ 2*(n+1)*q) :
    Q ≤ 4*(n+1)^2 := by
  have h1 : q*q ≤ (2*(n+1))*q := le_trans hg hfail
  have h2 : q ≤ 2*(n+1) := Nat.le_of_mul_le_mul_right h1 hq
  have h3 := Nat.mul_le_mul_left (2*(n+1)) h2
  nlinarith

/-- The exact successful comparator implies the correct floor decision
for the actual constructed irrational slope, at either endpoint n,n+1. -/
theorem ultra_checker_success (j n : Nat)
    (h : ultraExceeds (ultraDen j) (2*(n+1)*ultraDen j) = true) :
    mechanicalWord ultraSchedule.slope n =
      ATG.PaperIVSeries1077.ratWord (ultraNum j) (ultraDen j) n := by
  have ht := (ultraExceeds_exact _ _).mp h
  change 2*(n+1)*ultraDen j < ultraDen (j+1) at ht
  have hq : 0 < (ultraDen j:ℝ) := by exact_mod_cast ultra_den_pos j
  have hQ : 0 < (ultraDen (j+1):ℝ) := by exact_mod_cast ultra_den_pos (j+1)
  have hn : 0 < ((n+1:Nat):ℝ) := by positivity
  have htF : 2*((n+1:Nat):ℝ)*(ultraDen j:ℝ) < (ultraDen (j+1):ℝ) := by
    exact_mod_cast ht
  have htail := (ultraSchedule.slope_tail j).2
  change ultraSchedule.slope-(ultraNum j:ℝ)/(ultraDen j:ℝ) < 2/(ultraDen (j+1):ℝ) at htail
  have hlo := ultraSchedule.approx_le_slope j
  apply mechanicalWord_horizon (ultraNum j) (ultraDen j) n ultraSchedule.slope
    (ultra_den_pos j) hlo _ n (le_refl n)
  apply lt_trans (mul_lt_mul_of_pos_left htail hn)
  apply (lt_div_iff₀ hq).mpr
  have he : ((n+1:Nat):ℝ)*(2/(ultraDen (j+1):ℝ))*(ultraDen j:ℝ) =
      (2*((n+1:Nat):ℝ)*(ultraDen j:ℝ))/(ultraDen (j+1):ℝ) := by ring
  rw [he]
  exact (div_lt_iff₀ hQ).mpr (by simpa using htF)

theorem ultra_den_quadratic (j : Nat) : ultraDen j*ultraDen j ≤ ultraDen (j+1) := by
  have he : 1 ≤ ultraExp j := ultra_exp_ge_stage j |>.trans' (by omega)
  have hsq := square_le_decimal_pow (ultraExp j)
  have h2 : 2*ultraExp j ≤ ultraDen j := by
    by_cases h : ultraExp j=1
    · unfold ultraDen; rw [h]; decide
    · unfold ultraDen
      have hge : 2 ≤ ultraExp j := by omega
      exact le_trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hge) hsq
  have hnext : ultraDen j < ultraExp (j+1) := Nat.lt_pow_self (by decide : 1<10)
  have hmono : ultraExp j+ultraExp j ≤ ultraExp (j+1) := by omega
  unfold ultraDen
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hmono

theorem ultra_comparator_eventually_passes (n : Nat) :
    ultraExceeds (ultraDen (Nat.size (n+1)+1))
      (2*(n+1)*ultraDen (Nat.size (n+1)+1)) = true := by
  let j := Nat.size (n+1)+1
  have hsize : n+1 < 2^Nat.size (n+1) := Nat.lt_size_self _
  have he := ultra_exp_ge_stage j
  have hjdef : j = Nat.size (n+1)+1 := rfl
  have hpow : 2^(Nat.size (n+1)+1) ≤ ultraDen j := by
    unfold ultraDen
    have hbase := Nat.pow_le_pow_left (by decide : 2≤10) (Nat.size (n+1)+1)
    exact le_trans hbase (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : 2*(n+1)<ultraDen j := by
    rw [pow_succ] at hpow
    omega
  have hq0 := ultra_den_pos j
  have hm := Nat.mul_lt_mul_of_pos_right hq hq0
  apply (ultraExceeds_exact _ _).mpr
  change 2*(n+1)*ultraDen j < ultraDen (j+1)
  exact lt_of_lt_of_le hm (ultra_den_quadratic j)

end ATG.PaperIVSeries1078
