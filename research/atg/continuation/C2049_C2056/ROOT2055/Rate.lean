import Std
namespace Root2055
def L (b k i : Nat) : Nat := b ^ (k * (2*k)^i)
def rootExp (b k i : Nat) : Nat := b ^ ((2*k)^i)
theorem root_exact (b k i : Nat) : (rootExp b k i)^k = L b k i := by
  unfold rootExp L
  rw [← Nat.pow_mul, Nat.mul_comm ((2*k)^i) k]
theorem exp_next (b k i : Nat) : rootExp b k (i+1) = (L b k i)^2 := by
  unfold rootExp L
  rw [← Nat.pow_mul, Nat.pow_succ]
  congr 1
  ac_rfl
theorem L_next (b k i : Nat) : L b k (i+1) = (L b k i)^(2*k) := by
  unfold L
  rw [← Nat.pow_mul, Nat.pow_succ]
  congr 1
  exact (Nat.mul_assoc k ((2*k)^i) (2*k)).symm
theorem square_gap (x : Nat) (h : 2 ≤ x) : x < x*x := by
  have hm : 2*x ≤ x*x := Nat.mul_le_mul_right x h
  omega
theorem two_stage (T p q e₀ e₁ : Nat)
  (h₀ : T ≤ 2*p+e₀) (h₁ : p ≤ 2*q+e₁) :
  T ≤ 4*q+2*e₁+e₀ := by omega
theorem positive_two_stage (T p q e₀ e₁ : Nat)
  (h₀ : T ≤ 2*p+e₀) (h₁ : p ≤ 2*q+e₁)
  (h : 2*e₁+e₀<T) : 0<q := by omega
#print axioms root_exact
#print axioms exp_next
#print axioms L_next
#print axioms square_gap
#print axioms two_stage
#print axioms positive_two_stage
end Root2055
