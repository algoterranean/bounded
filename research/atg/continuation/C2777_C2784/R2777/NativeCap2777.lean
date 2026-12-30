import Std

namespace R2777

/-- MSB-first value of an explicit binary word. -/
def bitVal : List Bool → Nat → Nat
  | [], n => n
  | b::bs, n => bitVal bs (2*n + if b then 1 else 0)

/-- Compute the cap at every bit, never the full power. -/
def capEval (base cap : Nat) : List Bool → Nat → Nat
  | [], acc => acc
  | bit::bits, acc =>
      capEval base cap bits (min cap (acc*acc*(if bit then base else 1)))

theorem sat_mul (cap a b : Nat) :
    min cap (min cap a * min cap b) = min cap (a*b) := by
  by_cases ha : a≤cap
  · rw [Nat.min_eq_right ha]
    by_cases hb : b≤cap
    · rw [Nat.min_eq_right hb]
    · have hbc : cap≤b := by omega
      rw [Nat.min_eq_left hbc]
      cases a with
      | zero => simp
      | succ a =>
        have hc : cap ≤ (a+1)*cap := by
          simpa using Nat.mul_le_mul_right cap (show 1≤a+1 by omega)
        have hb' := Nat.le_trans hc (Nat.mul_le_mul_left (a+1) hbc)
        rw [Nat.min_eq_left hc, Nat.min_eq_left hb']
  · have hac : cap≤a := by omega
    rw [Nat.min_eq_left hac]
    by_cases hb : b≤cap
    · rw [Nat.min_eq_right hb]
      cases b with
      | zero => simp
      | succ b =>
        have hc : cap≤cap*(b+1) := by
          simpa using Nat.mul_le_mul_left cap (show 1≤b+1 by omega)
        have ha' := Nat.le_trans hc (Nat.mul_le_mul_right (b+1) hac)
        rw [Nat.min_eq_left hc, Nat.min_eq_left ha']
    · have hbc : cap≤b := by omega
      rw [Nat.min_eq_left hbc]
      cases cap with
      | zero => simp
      | succ c =>
        have hc : c+1≤(c+1)*(c+1) := by
          simpa using Nat.mul_le_mul_left (c+1) (show 1≤c+1 by omega)
        have hab := Nat.le_trans hc (Nat.mul_le_mul hac hbc)
        rw [Nat.min_eq_left hc, Nat.min_eq_left hab]

theorem sat_mul_right (cap a b : Nat) (hb : b ≤ cap) :
    min cap (min cap a * b) = min cap (a*b) := by
  simpa only [Nat.min_eq_right hb] using sat_mul cap a b

/-- The additional multiplier can exceed cap; saturation is still exact. -/
theorem sat_mul_left_any (cap a b : Nat) :
    min cap (min cap a * b) = min cap (a*b) := by
  by_cases hb : b≤cap
  · exact sat_mul_right cap a b hb
  · by_cases ha : a≤cap
    · rw [Nat.min_eq_right ha]
    · have hac : cap≤a := by omega
      rw [Nat.min_eq_left hac]
      cases b with
      | zero => simp
      | succ b =>
        have hc : cap≤cap*(b+1) := by
          simpa using Nat.mul_le_mul_left cap (show 1≤b+1 by omega)
        have hab := Nat.le_trans hc (Nat.mul_le_mul_right (b+1) hac)
        rw [Nat.min_eq_left hc, Nat.min_eq_left hab]

theorem sat_square_mul (cap a b : Nat) :
    min cap (min cap a * min cap a * b) = min cap (a*a*b) := by
  rw [← sat_mul_left_any cap (min cap a*min cap a) b, sat_mul,
      sat_mul_left_any]

theorem binary_cap_exact (base cap : Nat) (bits : List Bool) (n : Nat) :
    capEval base cap bits (min cap (base^n)) = min cap (base^(bitVal bits n)) := by
  induction bits generalizing n with
  | nil => rfl
  | cons b bs ih =>
    simp only [capEval, bitVal]
    rw [sat_square_mul]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_one]
      rw [show 2*n = n+n by omega, ← Nat.pow_add]
      exact ih _ 
    · simp only [↓reduceIte]
      have he : base^(2*n+1)=base^n*base^n*base := by
        rw [Nat.pow_succ, show 2*n=n+n by omega, Nat.pow_add]
      rw [← he]
      exact ih _

theorem deadline_exact (n tau : Nat) (bits : List Bool) :
    tau ≤ capEval (n+2) (tau+1) bits 1 ↔ tau≤(n+2)^(bitVal bits 0) := by
  have h := binary_cap_exact (n+2) (tau+1) bits 0
  simp only [Nat.pow_zero, Nat.min_eq_right (show 1≤tau+1 by omega)] at h
  rw [h]
  exact ⟨fun ht => Nat.le_trans ht (Nat.min_le_right _ _),
         fun ht => Nat.le_min.mpr ⟨by omega,ht⟩⟩

#print axioms sat_mul
#print axioms sat_mul_left_any
#print axioms sat_square_mul
#print axioms binary_cap_exact
#print axioms deadline_exact
end R2777
