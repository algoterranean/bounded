import Std

namespace L1532

theorem coverageIff (A F R : Prop) (proj : F → R ∨ A) (lift : R → F) :
    (F → A) ↔ (R → A) := by
  constructor
  · intro h r; exact h (lift r)
  · intro h f
    rcases proj f with r | a
    · exact h r
    · exact a

theorem positiveIff (A F R : Prop) (hOmit : ¬A)
    (proj : F → R ∨ A) (lift : R → F) : F ↔ R := by
  constructor
  · intro f
    rcases proj f with r | a
    · exact r
    · exact False.elim (hOmit a)
  · exact lift

theorem meetIdentity (A F R : Prop) (proj : F → R ∨ A) (lift : R → F) :
    (F ∨ A) ↔ (R ∨ A) := by
  constructor
  · intro h; rcases h with f | a
    · exact proj f
    · exact Or.inr a
  · intro h; rcases h with r | a
    · exact Or.inl (lift r)
    · exact Or.inr a

theorem chainComposition (A F R G : Prop) (p₁ : F → R ∨ A)
    (p₂ : R → G ∨ A) (l₁ : R → F) (l₂ : G → R) :
    (F → G ∨ A) ∧ (G → F) := by
  constructor
  · intro f
    rcases p₁ f with r | a
    · exact p₂ r
    · exact Or.inr a
  · intro g; exact l₁ (l₂ g)

#print axioms coverageIff
#print axioms positiveIff
#print axioms meetIdentity
#print axioms chainComposition

end L1532
