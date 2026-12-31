import Std
namespace Root3271
/-- A search with q independent binary coefficients fits the paid power
    whenever q ≤ j and each mode of the base has at least two coordinates. -/
theorem paidSearch (q j n : Nat) (hq : q ≤ j) (hn : 2 ≤ n) :
    2^q ≤ n^j := by
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hq) (Nat.pow_le_pow_left hn j)

/-- The explicit tensor stores a cube; a paid coefficient search fits
    even its one-mode dimension. -/
theorem paidDense (q j n : Nat) (hq : q ≤ j) (hn : 2 ≤ n) :
    2^q ≤ (n^j)^3 := by
  exact Nat.le_trans (paidSearch q j n hq hn)
    (by simpa using Nat.pow_le_pow_right (Nat.one_le_pow j n (by omega)) (by decide : 1 ≤ 3))

/-- Combining the retained block lower bound and scalar density estimate
    yields the near-linear absolute gap without assuming rank multiplicativity. -/
theorem nearLinear (g j sPow nPow : Nat)
    (hgap : j*sPow ≤ 2*g) (hdense : nPow ≤ 2*sPow) :
    j*nPow ≤ 4*g := by
  have h := Nat.mul_le_mul_left j hdense
  have h2 := Nat.mul_le_mul_left 2 hgap
  rw [←Nat.mul_assoc, Nat.mul_comm j 2, Nat.mul_assoc] at h
  omega

#print axioms paidSearch
#print axioms paidDense
#print axioms nearLinear
end Root3271
