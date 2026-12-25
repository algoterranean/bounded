import Std

namespace TrackA.Ascent

-- Each cover step removes at least half of the remaining instances.
theorem halving (a : Nat → Nat) (step : ∀ i, 2 * a (i+1) ≤ a i) (t : Nat) :
    2 ^ t * a t ≤ a 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ t) (step t)) ih

theorem exhaustion (a : Nat → Nat) (step : ∀ i, 2 * a (i+1) ≤ a i)
    (N : Nat) (size : a 0 ≤ 2 ^ N) : a (N+1) = 0 := by
  have h := Nat.le_trans (halving a step (N+1)) size
  apply Classical.byContradiction
  intro hne
  have ha : 1 ≤ a (N+1) := by omega
  have he := Nat.mul_le_mul_left (2 ^ (N+1)) ha
  rw [Nat.mul_one] at he
  have bad := Nat.le_trans he h
  rw [Nat.pow_succ] at bad
  have pos : 0 < 2 ^ N := Nat.pow_pos (by decide)
  omega

-- A full earlier slot may move, but only up to its cap.
theorem descent (g earlier raw old new : Nat)
    (h1 : 3 * earlier < g) (h2 : 2 * raw ≤ g)
    (h3 : new + g ≤ old + earlier + raw) : new < old := by omega

-- Batch elimination buys a drop even when the full history changes.
theorem pivots (drop history raw old new : Nat)
    (p : 4 * history < drop) (q : 2 * raw ≤ drop)
    (h : new + drop ≤ old + history + raw) : new < old := by omega

#print axioms halving
#print axioms exhaustion
#print axioms descent
#print axioms pivots
end TrackA.Ascent
