import Std
namespace A2125
theorem xor_monomial_two (a b c d : Bool) :
  (Bool.xor a b && Bool.xor c d) =
    Bool.xor (Bool.xor (a && c) (a && d))
      (Bool.xor (b && c) (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem separating_functional {S : Type} (zero : S) (P : S → Prop)
  (p : S → Bool) (h : ∀ s, P s → p s = false)
  (hz : p zero = true) : ¬ P zero := by
  intro he
  have hn := h zero he
  rw [hz] at hn
  contradiction
theorem union_annihilator {A S : Type} (P : A → S → Prop)
  (f : S → Bool) : (∀ s, (∃ a, P a s) → f s = false) ↔
    (∀ a s, P a s → f s = false) := by
  constructor
  · intro h a s hp
    exact h s ⟨a,hp⟩
  · intro h s hp
    obtain ⟨a,ha⟩ := hp
    exact h a s ha
theorem pure_ann_tensor (x y p q : Bool) (hp : p = false) (hq : q = false) :
  Bool.xor (p && y) (x && q) = false := by simp [hp,hq]
theorem geometric_partition (f g h : Bool) :
  Bool.xor (f && g) (f && !g && h) =
    (f && (g || h)) := by
  cases f <;> cases g <;> cases h <;> decide
#print axioms xor_monomial_two
#print axioms separating_functional
#print axioms union_annihilator
#print axioms pure_ann_tensor
#print axioms geometric_partition
end A2125
