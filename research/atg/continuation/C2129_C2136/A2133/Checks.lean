import Std
namespace A2133
theorem change_basis (a b : Bool) :
 Bool.xor a b = Bool.xor (a && !b) (b && !a) := by
 cases a <;> cases b <;> decide
theorem binder_transport (a b p : Bool) :
 Bool.xor (a && b && p) (a && !b && p) = (a && p) := by
 cases a <;> cases b <;> cases p <;> decide
theorem literal_branch_split (a f p : Bool) :
 Bool.xor (a && f && p) (a && !f && p) = (a && p) := by
 cases a <;> cases f <;> cases p <;> decide
theorem pivot_square (x y : Bool) :
 Bool.xor (x && x) (y && y) = (Bool.xor x y && Bool.xor x y) := by
 cases x <;> cases y <;> decide
theorem extension_labels {A B : Type} (proj : A → B) (f : A → Prop)
 (g : B → Prop) (h : ∀ a, f a → g (proj a))
 (b : B) : (∃ a, proj a = b ∧ f a) → g b := by
 intro he
 obtain ⟨a,ha,hf⟩ := he
 rw [← ha]
 exact h a hf
#print axioms change_basis
#print axioms binder_transport
#print axioms literal_branch_split
#print axioms pivot_square
#print axioms extension_labels
end A2133
