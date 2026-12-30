import Std
namespace L1685
-- Witness transport at a colliding representative, not just Boolean equisatisfiability.
def collision_move {R S T G : Type} (up : Sum R T → G)
    (down : G → Sum R S) (w : T) : Sum R S := down (up (Sum.inr w))
theorem collision_move_eq {R S T G : Type} (up : Sum R T → G) (down : G → Sum R S) (w : T) : collision_move up down w = down (up (Sum.inr w)) := rfl
-- The same proof as explicit branch witnesses, avoiding classical choice.
theorem collision_prop {R S T G : Prop} (up : R ∨ T → G)
    (down : G → R ∨ S) : R ∨ S ∨ T → R ∨ S := by
  intro h
  rcases h with r | s | t
  · exact Or.inl r
  · exact Or.inr s
  · exact down (up (Or.inr t))
theorem missing_positive {R S : Prop} (r : R) : R ∨ S := Or.inl r
theorem distinct_exclusion {P : Prop} {n : Nat} (A : Fin n → Prop)
    (up : ∀ i, P → A i) (bad : ∃ i, ¬ A i) : ¬ P := by
  intro p
  obtain ⟨i,h⟩ := bad
  exact h (up i p)
#print axioms collision_move
#print axioms collision_move_eq
#print axioms collision_prop
#print axioms missing_positive
#print axioms distinct_exclusion
end L1685
