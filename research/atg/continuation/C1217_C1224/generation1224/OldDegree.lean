import Std

namespace C1224

/-- A single fixed C0 covers the polynomial native-runtime exponent upper
bound for every m. This does not implement the native machine. -/
theorem quadratic_degree_dominates (m k j : Nat) :
    j + ((m + 2) * k + k) ≤ (m + (j + 3*k + 1))^2 := by
  let t := j + 3*k + 1
  have ht : 1 ≤ t := by omega
  have hk : k ≤ t := by omega
  have h1 : m*k ≤ m*t := Nat.mul_le_mul_left m hk
  have h2 : j + ((m+2)*k+k) ≤ (m+1)*t := by
    rw [Nat.add_mul, Nat.add_mul]
    simp only [Nat.one_mul] at *
    omega
  have h3 : (m+1)*t ≤ (m+t)*(m+t) :=
    Nat.mul_le_mul (by omega) (by omega)
  simpa [Nat.pow_succ, t] using Nat.le_trans h2 h3

/-- For the literal rectangle bound, the original length d can always be
charged to the emitted W word itself, not merely encoded in binary. -/
theorem old_rectangle_length (d tau : Nat) : d ≤ (d+1)*(tau+1)+1 := by
  have h : (d+1)*1 ≤ (d+1)*(tau+1) :=
    Nat.mul_le_mul_left (d+1) (by omega)
  omega

#print axioms quadratic_degree_dominates
#print axioms old_rectangle_length

end C1224
