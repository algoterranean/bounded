import Std
namespace Z1754
theorem halve_lt (r s : Nat) (hr : r > 0) (h : 2*s ≤ r) : s < r := by omega

theorem chain_product (r : Nat → Nat) (h : ∀ i, 2*r (i+1) ≤ r i) (k : Nat) :
    2^k*r k ≤ r 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (h k)) ih

theorem chain_cap (r : Nat → Nat) (h : ∀ i, 2*r (i+1) ≤ r i)
    (k : Nat) (hr : r k > 0) : 2^k ≤ r 0 := by
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (2^k) (show 1 ≤ r k by omega))
    (chain_product r h k)

theorem grade_safety {F S W J : Type} (Valid : F → S → Prop) (Val : F → W → Prop)
    (Target : J → Prop) (apply : F → S → W → J)
    (sound : ∀ f s w, Valid f s → Val f w → Target (apply f s w))
    (hidden : ¬∃ j, Target j) (f : F) (s : S) (hv : Valid f s) :
    ¬∃ w, Val f w := by
  intro ⟨w, hw⟩
  exact hidden ⟨apply f s w, sound f s w hv hw⟩

theorem provenance_budget (old child parent cap : Nat)
    (ho : old ≤ cap) (hp : parent ≤ cap) (hc : child ≤ parent) :
    max old child ≤ cap := by omega

#print axioms halve_lt
#print axioms chain_product
#print axioms chain_cap
#print axioms grade_safety
#print axioms provenance_budget
end Z1754
