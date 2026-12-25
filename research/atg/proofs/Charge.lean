import Std

set_option linter.unusedSimpArgs false
namespace TrackA
/-- Numerical part of the protected batch charge, using natural lengths. -/
theorem protected_charge (t w p : Nat) (incoming : 2*w ≤ t+p)
    (width_bound : 9*p ≤ w) : 17*p ≤ t ∧ 17*w ≤ 9*t := by
  omega

/-- The supporting line under the integer squares in PI-11. -/
theorem cap_line (k r : Nat) : ((r+r)+1)*k ≤ k*k + r*(r+1) := by
  rcases Nat.le_total k r with h | h
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h
    subst r
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm]
    omega
  · by_cases eq : k = r
    · subst k
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm]
      omega
    have hh : r+1 ≤ k := by omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hh
    subst k
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm]
    omega
#print axioms protected_charge
#print axioms cap_line
end TrackA

