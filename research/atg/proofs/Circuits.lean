import Std
namespace TrackA

-- One decision request. If a supplied witness forces an evaluation
-- and every such vector forces a witness, there is a recovery via the vector.
theorem two_children {U B : Type} (accept : U → Prop) (good : B → Prop)
    (u : U) (recover : U → B)
    (blocked : ¬ (accept u ∧ good (recover u))) :
    (¬ accept u) ∨ (accept u ∧ ¬ good (recover u)) := by
  by_cases h : accept u
  · exact Or.inr ⟨h, fun g => blocked ⟨h,g⟩⟩
  · exact Or.inl h

theorem forget_plant {P U B : Type} (eval : U → Prop)
    (unique : ∀ x y, eval x → eval y → x = y)
    (propose : P → U) (recover : U → B) (p q : P)
    (first : eval (propose p)) (second : eval (propose q)) :
    recover (propose p) = recover (propose q) :=
  congrArg recover (unique _ _ first second)

theorem accept_iff {B U : Type} (good : B → Prop) (accept : U → Prop)
    (readOut : U → B)
    (sound : ∀ u, accept u → good (readOut u))
    (complete : ∀ b, good b → ∃ u, accept u) :
    (∃ b, good b) ↔ ∃ u, accept u := by
  constructor
  · rintro ⟨b,h⟩
    exact complete b h
  · rintro ⟨u,h⟩
    exact ⟨readOut u, sound u h⟩

theorem merge_bit (a b : Bool) (dedup : ¬(a = true ∧ b = true)) :
    (a ^^ b) = (a || b) := by
  cases a <;> cases b <;> simp_all

#print axioms two_children
#print axioms forget_plant
#print axioms accept_iff
#print axioms merge_bit
end TrackA
