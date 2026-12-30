import Std
namespace CycleL1257
def growth (n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => (growth n i)^2+1

theorem growth_pos (n i : Nat) (hn : 0<n) : 0 < growth n i := by
  induction i with
  | zero => exact hn
  | succ i ih => simp [growth]

theorem growth_lower (n i : Nat) : n^(2^i) ≤ growth n i := by
  induction i with
  | zero => simp [growth]
  | succ i ih =>
    calc
      n^(2^(i+1)) = (n^(2^i))^2 := by rw [Nat.pow_succ, Nat.pow_mul]
      _ ≤ (growth n i)^2 := Nat.pow_le_pow_left ih 2
      _ ≤ growth n (i+1) := by simp [growth]

theorem growth_upper (n i : Nat) (hn : 0<n) :
    growth n i + 1 ≤ (n+1)^(2^i) := by
  induction i with
  | zero => simp [growth]
  | succ i ih =>
    have hp := growth_pos n i hn
    calc
      growth n (i+1) + 1 ≤ (growth n i + 1)^2 := by
        simp only [growth, Nat.add_comm, Nat.pow_succ, Nat.pow_zero]
        simp only [Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega
      _ ≤ ((n+1)^(2^i))^2 := Nat.pow_le_pow_left ih 2
      _ = (n+1)^(2^(i+1)) := by symm; rw [Nat.pow_succ, Nat.pow_mul]

#print axioms growth_lower
#print axioms growth_upper
end CycleL1257
