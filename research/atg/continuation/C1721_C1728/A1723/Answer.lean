import Std
namespace A1723
theorem negative_classifier {S C : Prop}
    (sound : C → ¬S) (cover : ¬S → C) : C ↔ ¬S :=
  ⟨sound,cover⟩
theorem hard_neg_absent {S C : Prop}
    (safe : ¬ (S ∧ C)) (nohard : ¬ (¬ S ∧ ¬ C)) :
    (S ∨ C) ∧ ¬ (S ∧ C) := by
  constructor
  · by_cases hs : S
    · exact Or.inl hs
    · by_cases hc : C
      · exact Or.inr hc
      · exact False.elim (nohard ⟨hs,hc⟩)
  · exact safe
theorem selected_answer_closure {α : Type} (P : α → Prop) (ans : α)
    (h : P ans) : ∃ x, P x := ⟨ans,h⟩
theorem roster_none {α : Type} (L : List α) (Bad : α → Prop) :
    (¬ ∃ x, x ∈ L ∧ Bad x) ↔ (∀ x ∈ L, ¬ Bad x) := by
  constructor
  · intro h x hx hb
    exact h ⟨x,hx,hb⟩
  · rintro h ⟨x,hx,hb⟩
    exact h x hx hb
#print axioms negative_classifier
#print axioms hard_neg_absent
#print axioms selected_answer_closure
#print axioms roster_none
end A1723
