import Std
namespace Pruning2839
/-- The union of removed sets has boundary at most e+H*r. While r is at
most half the graph, expansion 2H forces H*r≤e. -/
theorem small_removed (H r e cut : Nat) (hexp : 2*H*r ≤ cut)
    (hcut : cut ≤ e+H*r) : H*r ≤ e := by
  rw [Nat.mul_assoc] at hexp
  omega

/-- A first crossing beyond half cannot occur: previous union small,
new piece ≤ half of the remaining graph. We only need the weaker estimate
2H*r'≤H*n+2e. -/
theorem cannot_cross (H n r e cut : Nat)
    (hwide : 8*e < H*n)
    (hsize : 2*H*r ≤ H*n+2*e)
    (hexp : 2*H*n ≤ 2*H*r+cut)
    (hcut : cut ≤ e+H*r) : False := by
  rw [Nat.mul_assoc] at hsize
  rw [Nat.mul_assoc, Nat.mul_assoc] at hexp
  omega

theorem crossing_size_bound (H n prev s e : Nat)
    (hprev : H*prev ≤ e) (hnew : 2*s ≤ n) :
    2*H*(prev+s) ≤ H*n+2*e := by
  have hh := Nat.mul_le_mul_left H hnew
  simp only [Nat.mul_add]
  rw [Nat.mul_assoc, Nat.mul_assoc]
  rw [← Nat.mul_assoc, Nat.mul_comm H 2, Nat.mul_assoc] at hh
  omega

theorem no_damage_if_small (H r e : Nat) (hsmall : e < H)
    (hremoved : H*r ≤ e) : r=0 := by
  by_cases h : r=0
  · exact h
  · have hp : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr h
    have hh := Nat.mul_le_mul_left H hp
    simp only [Nat.mul_one] at hh
    omega

theorem two_power_dominates (j : Nat) : j+1 < 2^(j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

/-- Exact multiplicity B=2^b and H≥b+1: if e≥H, candidate roots
must outnumber the discarded vertices r with H*r≤e. -/
theorem cap_candidate_surplus (b H e r : Nat) (hH : b+1 ≤ H)
    (he : H ≤ e) (hr : H*r ≤ e) : 2^b*r < 2^e := by
  let j := e-H
  have hj : e=H+j := by dsimp [j]; omega
  have hp : H*1 ≤ H := by simp
  have hpos : 1 ≤ H := by omega
  have hrr : r≤j+1 := by
    by_cases h : r≤j+1
    · exact h
    · have hge : j+2 ≤ r := by omega
      have hm := Nat.mul_le_mul_left H hge
      have hjm : j+1 ≤ H*(j+1) := by simpa using Nat.mul_le_mul_right (j+1) hpos
      rw [show j+2 = (j+1)+1 by omega, Nat.mul_add, Nat.mul_one] at hm
      omega
  have hpow : r < 2^(j+1) := Nat.lt_of_le_of_lt hrr (two_power_dominates j)
  have hmult := Nat.mul_lt_mul_of_pos_left hpow (Nat.two_pow_pos b)
  rw [← Nat.pow_add] at hmult
  exact Nat.lt_of_lt_of_le hmult (Nat.pow_le_pow_right (by decide) (by omega))
#print axioms small_removed
#print axioms cannot_cross
#print axioms crossing_size_bound
#print axioms no_damage_if_small
#print axioms two_power_dominates
#print axioms cap_candidate_surplus
end Pruning2839
