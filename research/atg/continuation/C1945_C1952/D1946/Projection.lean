import Std
namespace D1946

theorem projected_coverage (old : α → Prop) (new : β → Prop)
    (project : α → β) (lift : β → α)
    (fwd : ∀ w, old w → new (project w))
    (rev : ∀ b, new b → old (lift b)) :
    (∃ w, old w) ↔ ∃ b, new b := by
  constructor
  · intro ⟨w,h⟩; exact ⟨project w, fwd w h⟩
  · intro ⟨b,h⟩; exact ⟨lift b, rev b h⟩

theorem projection_unique (lift : β → α) (project : α → β)
    (old : α → Prop) (roundtrip : ∀ w, old w → lift (project w) = w)
    {w₁ w₂ : α} (h₁ : old w₁) (h₂ : old w₂)
    (he : project w₁ = project w₂) : w₁ = w₂ := by
  rw [← roundtrip w₁ h₁, ← roundtrip w₂ h₂, he]

theorem hitting_preserved (C : List α) (lit : α → Prop) :
    (∃ a ∈ C, lit a) ↔ (∃ a, a ∈ C ∧ lit a) := Iff.rfl

theorem projected_failure (Window : Prop) (positive earlier : Prop)
    (search : Window → positive → earlier) (hp : positive) (hn : ¬earlier) :
    ¬Window := fun hw => hn (search hw hp)

#print axioms projected_coverage
#print axioms projection_unique
#print axioms hitting_preserved
#print axioms projected_failure
end D1946
