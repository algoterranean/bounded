import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace ATG.Prune2836

-- h=2H. Once a removed union is smaller than half, its original
-- cut gives 2H*r ≤ e+H*r, hence H*r ≤ e.
theorem small_removed (H r e : ℕ) (h : 2*H*r ≤ e+H*r) : H*r ≤ e := by
  nlinarith

-- At the first attempted crossing, r' ≤ (n+r)/2. Previous small_removed
-- and expansion of complement contradict the accumulated cut.
theorem no_crossing (H n e r r' : ℕ)
    (hprev : H*r ≤ e) (hstep : 2*r' ≤ n+r)
    (hcut : 2*H*n ≤ 3*H*r' + e) (hbig : 2*H*n > 10*e) : False := by
  have hmul := Nat.mul_le_mul_left H hstep
  nlinarith

theorem remain_majority (H n e r : ℕ) (hH : 0 < H)
    (hprev : H*r ≤ e) (hbig : 2*H*n > 10*e) : 2*r < n := by
  by_contra hn
  have h := Nat.mul_le_mul_left H (Nat.le_of_not_gt hn)
  nlinarith

theorem no_damage (H e r : ℕ) (h : H*r ≤ e) (he : e < H) : r = 0 := by
  by_contra hr
  have hm := Nat.mul_le_mul_left H (Nat.one_le_iff_ne_zero.mpr hr)
  simp only [Nat.mul_one] at hm
  omega

-- cap arithmetic: B*n ≤ C*n, whereas C ≤ 2B−1 and k<n.
theorem cap_lower (B C n k : ℕ) (h : B ≤ C) :
    B*n ≤ C*n+k := by
  exact (Nat.mul_le_mul_right n h).trans (Nat.le_add_right _ _)

theorem cap_upper (B C n k : ℕ) (h : C < 2*B) (hk : k<n) :
    C*n+k < 2*B*n := by
  have hm := Nat.mul_le_mul_right n (show C+1 ≤ 2*B by omega)
  nlinarith

#print axioms small_removed
#print axioms no_crossing
#print axioms remain_majority
#print axioms no_damage
#print axioms cap_lower
#print axioms cap_upper
end ATG.Prune2836
