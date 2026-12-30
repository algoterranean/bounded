import Std
namespace ROOT1439

-- Units scaled by 2^(n+1): Q = 3M, T = 3M + s(M-1), M = 2^n.
-- This is the exact rational comparison 7/6, without floating point.
theorem witness_gap (M s : Nat) (hm : 2 ≤ M) (hs : 1 ≤ s) :
    7*(3*M) ≤ 6*(3*M+s*(M-1)) := by
  have hh : 1*(M-1) ≤ s*(M-1) := Nat.mul_le_mul_right (M-1) hs
  omega

theorem no_witness_equal (M : Nat) :
    3*M + 0*(M-1) = 3*M := by simp

theorem power_gap (a b N : Nat) (h : 7*b ≤ 6*a) :
    7^N*b^N ≤ 6^N*a^N := by
  have hk := Nat.pow_le_pow_left h N
  simpa [Nat.mul_pow] using hk

#print axioms witness_gap
#print axioms no_witness_equal
#print axioms power_gap
end ROOT1439
