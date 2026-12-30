import Std
namespace Z1782
def tag (b : Nat) : Nat → Nat
  | 0 => b
  | n+1 => (tag b n)^2

theorem tag_pos (b n : Nat) (hb : 2 ≤ b) : 2 ≤ tag b n := by
  induction n with
  | zero => simpa [tag]
  | succ n ih =>
    rw [tag, Nat.pow_two]
    have h := Nat.mul_le_mul_left (tag b n) (show 1 ≤ tag b n by omega)
    simp only [Nat.mul_one] at h
    exact Nat.le_trans ih h

theorem tag_step (b n : Nat) (hb : 2 ≤ b) : tag b n < tag b (n+1) := by
  have h := tag_pos b n hb
  rw [tag, Nat.pow_two]
  have hmul := Nat.mul_lt_mul_of_pos_left (show 1 < tag b n by omega) (show tag b n > 0 by omega)
  simpa using hmul

theorem tag_formula (b n : Nat) : tag b n = b^(2^n) := by
  induction n with
  | zero => simp [tag]
  | succ n ih =>
    rw [tag, ih, show 2^(n+1) = 2^n * 2 by exact Nat.pow_succ 2 n, Nat.pow_mul]

theorem rounding (b n L : Nat) (hlo : tag b n ≤ L) (hhi : L < tag b (n+1)) :
    L < tag b (n+1) ∧ tag b (n+1) ≤ L^2 := by
  refine ⟨hhi,?_⟩
  rw [tag]
  exact Nat.pow_le_pow_left hlo 2

theorem capped_recovery (b n j : Nat) (hb : 2 ≤ b) (hj : j ≤ n) :
    tag b j ≤ tag b n := by
  rw [tag_formula, tag_formula]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hj)

theorem disjoint_round_intervals (L K c : Nat) (h : L^c < K) :
    ¬∃ t, L ≤ t ∧ t ≤ L^c ∧ K ≤ t := by
  intro ⟨t,_,ht,hk⟩
  exact (Nat.not_lt_of_ge (Nat.le_trans hk ht)) h

#print axioms tag_pos
#print axioms tag_step
#print axioms tag_formula
#print axioms rounding
#print axioms capped_recovery
#print axioms disjoint_round_intervals
end Z1782
