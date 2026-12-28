import Std
namespace CycleZ1595
-- Conditional expectation greedy step (after clearing positive denominators).
theorem avg_pos_child (a b : Int) (h : 0 < a+b) : 0 < a ∨ 0 < b := by omega
theorem avg_child (a b c : Int) (h : 2*c = a+b) : c ≤ a ∨ c ≤ b := by omega
theorem positive_minorant_accepts (p f : Int) (h : p ≤ f) (hp : 0 < p)
    (hf : f = 0 ∨ f = 1) : f = 1 := by omega
theorem union_minorant (failed : Nat) :
    (1 : Int) - (failed : Int) ≤ (if failed = 0 then 1 else 0) := by
  split <;> omega
theorem nonzero_difference {R : Type} [Sub R] [OfNat R 0]
    (a b : R) (hzero : (0:R) - 0 = 0) (h : a-b ≠ 0) :
    a ≠ 0 ∨ b ≠ 0 := by
  classical
  by_cases ha : a = 0
  · right
    intro hb
    apply h
    simp [ha,hb,hzero]
  · exact Or.inl ha
theorem support_lower_step (w q m : Nat) (hm : q ≤ m) (h : 2^(m-q) ≤ w) :
    2^(m+1-q) ≤ w+w := by
  have he : m+1-q = m-q+1 := by omega
  rw [he,Nat.pow_succ]
  omega
#print axioms avg_pos_child
#print axioms avg_child
#print axioms positive_minorant_accepts
#print axioms union_minorant
#print axioms nonzero_difference
#print axioms support_lower_step
end CycleZ1595
