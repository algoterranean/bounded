import Std
namespace D1986

theorem resolution_sound (A B P : Prop)
    (h₁ : A ∨ P) (h₂ : B ∨ ¬P) : A ∨ B := by
  rcases h₁ with ha | hp
  · exact Or.inl ha
  · rcases h₂ with hb | hn
    · exact Or.inr hb
    · exact False.elim (hn hp)

theorem or_contraction (A B Rest Z : Prop)
    (src : A ∨ B ∨ Rest)
    (ha : A → Z) (hb : B → Z) : Z ∨ Rest := by
  rcases src with a | h
  · exact Or.inl (ha a)
  · rcases h with b | r
    · exact Or.inl (hb b)
    · exact Or.inr r

theorem or_expansion (A B Rest Z : Prop)
    (src : Z ∨ Rest) (hz : Z → A ∨ B) : A ∨ B ∨ Rest := by
  rcases src with z | r
  · rcases hz z with a | b
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr r)

theorem copy_transport (A B Rest : Prop) (h : A ↔ B) : A ∨ Rest ↔ B ∨ Rest := by
  constructor
  · intro x; rcases x with a | r
    · exact Or.inl (h.mp a)
    · exact Or.inr r
  · intro x; rcases x with b | r
    · exact Or.inl (h.mpr b)
    · exact Or.inr r

theorem proof_source_transport (r : Nat) (q q' : Fin r → Prop)
    (replay : ∀ i, q' i → q i) (wins : ∃ i, ¬q i) : ∃ i, ¬q' i := by
  rcases wins with ⟨i,hi⟩
  exact ⟨i,fun h => hi (replay i h)⟩

#print axioms resolution_sound
#print axioms or_contraction
#print axioms or_expansion
#print axioms copy_transport
#print axioms proof_source_transport
end D1986
