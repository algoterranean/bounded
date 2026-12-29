import Std
namespace L1722
theorem necessity_exponent (d j : Nat) : d*(j+1)=d*j+d := by
  simp [Nat.mul_add]
theorem slope_absorbed (K C j : Nat) (h : 2 ≤ j) :
    K*j+C ≤ (2*K+C)*(j-1) := by
  have ht : j ≤ 2*(j-1) := by omega
  have hu : 1 ≤ j-1 := by omega
  calc
    K*j+C ≤ K*(2*(j-1))+C*(j-1) :=
      Nat.add_le_add (Nat.mul_le_mul_left K ht) (by simpa using Nat.mul_le_mul_left C hu)
    _ = (2*K+C)*(j-1) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm K 2]
theorem first_window (m p F K C : Nat) (hm : m ≤ p+F+2)
    (h : ∀ n a b : Nat, a ≤ b → a^n ≤ b^n) :
    m^(K+C) ≤ (p+F+2)^(K+C) := h _ _ _ hm
theorem horizon_absorbed (N d : Nat)
    (h : ∀ k l : Nat, k ≤ l → N^k ≤ N^l) :
    N^(2*d) ≤ N^((d+2)^2) := by
  apply h
  have h1 : 2*d ≤ (d+2)*2 := by omega
  have h2 : (d+2)*2 ≤ (d+2)*(d+2) :=
    Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_trans h1 (by simpa [Nat.pow_succ] using h2)
#print axioms necessity_exponent
#print axioms slope_absorbed
#print axioms first_window
#print axioms horizon_absorbed
end L1722
