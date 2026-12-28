import Init
namespace Z1468

theorem free_enumeration_complete {A B : Type}
    (valid : A → Prop) (free : A → B) (reconstruct : B → A)
    (covered : B → Prop)
    (exact : ∀ a, valid a → reconstruct (free a) = a)
    (coverage : ∀ a, valid a → covered (free a)) :
    (∃ a, valid a) → ∃ b, covered b ∧ valid (reconstruct b) := by
  rintro ⟨a,h⟩
  refine ⟨free a,coverage a h,?_⟩
  rw [exact a h]
  exact h

theorem verified_reconstruction_sound {A B : Type}
    (valid : A → Prop) (reconstruct : B → A) (covered : B → Prop) :
    (∃ b, covered b ∧ valid (reconstruct b)) → ∃ a, valid a := by
  rintro ⟨b,_,h⟩
  exact ⟨reconstruct b,h⟩

theorem affine_inconsistency_sound {A : Type}
    (valid affine : A → Prop) (necessary : ∀ a, valid a → affine a)
    (inconsistent : ¬∃ a, affine a) : ¬∃ a, valid a := by
  rintro ⟨a,h⟩
  exact inconsistent ⟨a,necessary a h⟩

theorem separated_components {A I : Type}
    (valid : A → Prop) (localValid : I → A → Prop)
    (assemble : (I → A) → A)
    (assembly : ∀ f, (∀ i, localValid i (f i)) → valid (assemble f))
    (witnesses : I → A) (h : ∀ i, localValid i (witnesses i)) :
    ∃ a, valid a := ⟨assemble witnesses,assembly witnesses h⟩

#print axioms free_enumeration_complete
#print axioms verified_reconstruction_sound
#print axioms affine_inconsistency_sound
#print axioms separated_components
end Z1468
