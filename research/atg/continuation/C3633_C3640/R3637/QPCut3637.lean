import Std
namespace R3637

def cutBound (s k : Nat) : Nat := 2^(s^k)

theorem monotone_bound (s k j : Nat) (hs : 1≤s) (hkj : k≤j) :
    cutBound s k ≤ cutBound s j := by
  unfold cutBound
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hs hkj)

theorem polynomial_closure (s k c : Nat) (_hs : 2≤s) (hc : c≤s) :
    (cutBound s k)^c ≤ cutBound s (k+1) := by
  unfold cutBound
  rw [← Nat.pow_mul, Nat.pow_succ s k]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)

theorem qp_closure (s k c : Nat) :
    2^((s^k)^c) = cutBound s (k*c) := by
  rw [cutBound,Nat.pow_mul]

theorem qp_timely (s k c n t : Nat) (ht : t≤2^((s^k)^c))
    (h : s^(k*c)≤2^s) : t≤(n+2)^(2^s) := by
  rw [←Nat.pow_mul] at ht
  exact Nat.le_trans ht (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_left (by omega) _))

theorem degree_in_cut (s : Nat) : 2^s = cutBound s 1 := by simp [cutBound]

end R3637
#print axioms R3637.monotone_bound
#print axioms R3637.polynomial_closure
#print axioms R3637.qp_closure
#print axioms R3637.qp_timely
#print axioms R3637.degree_in_cut
