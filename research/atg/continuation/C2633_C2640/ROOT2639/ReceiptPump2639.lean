import Std
namespace ReceiptPump2639

/-- A fixed minimum growth factor on lengths suffices: repeated
actual receipts may pay scratch even without a payment axiom. -/
theorem growth_iterate (s : Nat → Nat) (t u : Nat)
    (h0 : t ≤ s 0) (step : ∀ j, s j * u ≤ s (j+1)) :
    ∀ j, t * u^j ≤ s j := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right u ih) (step j)

theorem square_paid_of_fixed_growth (s : Nat → Nat) (t u r : Nat)
    (h0 : t ≤ s 0) (step : ∀ j, s j * u ≤ s (j+1))
    (cover : t ≤ u^r) : t*t ≤ s r := by
  exact Nat.le_trans (Nat.mul_le_mul_left t cover)
    (growth_iterate s t u h0 step r)

theorem stable_growth (s : Nat → Nat) (factor : Nat → Nat) (t : Nat)
    (hf : ∀ a b, a ≤ b → factor a ≤ factor b)
    (h1 : ∀ a, 1 ≤ factor a) (h0 : t ≤ s 0)
    (hs : ∀ j, s j * factor (s j) ≤ s (j+1)) :
    ∀ j, s j * factor t ≤ s (j+1) := by
  have hlow : ∀ j, t ≤ s j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      have hb : s j ≤ s j * factor (s j) := by
        have ht := Nat.mul_le_mul_left (s j) (h1 (s j))
        simpa using ht
      exact Nat.le_trans ih (Nat.le_trans hb (hs j))
  intro j
  exact Nat.le_trans (Nat.mul_le_mul_left (s j) (hf t (s j) (hlow j))) (hs j)

/-- If a floor root u has t < (u+1)^h and u≥2, its 2h-th power
already dominates t. No real logs or asymptotics in this kernel. -/
theorem floor_root_powers (t u h : Nat) (hu : 2 ≤ u)
    (hroot : t < (u+1)^h) : t ≤ u^(2*h) := by
  have hm : u+1 ≤ u*u := by
    have hm' : u+u ≤ u*u := by
      have q := Nat.mul_le_mul_left u hu
      simpa [Nat.mul_succ, Nat.mul_one] using q
    omega
  have hp : (u+1)^h ≤ (u*u)^h := Nat.pow_le_pow_left hm h
  rw [← Nat.pow_two, ← Nat.pow_mul] at hp
  exact Nat.le_trans (Nat.le_of_lt hroot) hp

#print axioms growth_iterate
#print axioms square_paid_of_fixed_growth
#print axioms stable_growth
#print axioms floor_root_powers
end ReceiptPump2639
