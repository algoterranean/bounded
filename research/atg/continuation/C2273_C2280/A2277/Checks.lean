import Std
namespace A2277
theorem unary_clock (m n t : Nat) (h : t ≤ 2^m) : t ≤ (n+2)^m := by
 exact Nat.le_trans h (Nat.pow_le_pow_left (by omega) _)
theorem clock_rectangle (m d t : Nat) (hd : d ≤ m) (ht : t ≤ m) :
 (d+1)*(t+1)+1 ≤ (m+2)*(m+2) := by
 have h : (d+1)*(t+1) ≤ (m+1)*(m+1) :=
  Nat.mul_le_mul (by omega) (by omega)
 have h2 : (m+1)*(m+1)+1 ≤ (m+2)*(m+2) := by
  simp [Nat.add_mul,Nat.mul_add]
  omega
 exact Nat.le_trans (Nat.succ_le_succ h) h2
theorem orbit_closed (H : Nat → Nat) (hmono : ∀ a b, a ≤ b → H a ≤ H b)
 (r : Nat → Nat) (hr : ∀ j, r (j+1)=H (r j))
 (n j : Nat) (hn : n ≤ r j) : H n ≤ r (j+1) := by
 rw [hr]
 exact hmono n (r j) hn
theorem degree_in_cut (r : Nat → Nat) (m : Nat)
 (h0 : r 0=m) : ∃ j, m ≤ r j := by
 exact ⟨0,by simp [h0]⟩
theorem iterated_exp_comparison (x qA : Nat) (h : qA < 2^x) :
 qA + 1 ≤ 2^x := by omega
#print axioms unary_clock
#print axioms clock_rectangle
#print axioms orbit_closed
#print axioms degree_in_cut
#print axioms iterated_exp_comparison
end A2277
