import Lean


theorem guarded_win (g oldFail terminalFail : Prop)
    (old : ¬g → oldFail) (term : g → terminalFail) :
    oldFail ∨ terminalFail := by
  classical
  by_cases h : g
  · exact Or.inr (term h)
  · exact Or.inl (old h)

theorem decoder_search {X A Z : Type}
    (R : X → A → Prop) (reach : X → Z → Prop)
    (extract : X → Z → A) (dec : X → Z)
    (realize : ∀ x, (∃ a, R x a) → ∃ z, reach x z)
    (coverage : ∀ x, (∃ z, reach x z) → reach x (dec x))
    (sound : ∀ x z, reach x z → R x (extract x z)) :
    ∀ x, (∃ a, R x a) ↔ R x (extract x (dec x)) := by
  intro x
  constructor
  · intro h
    exact sound x _ (coverage x (realize x h))
  · intro h
    exact ⟨_,h⟩

theorem mixed_bucket_refutes {F B : Type} (h : F → B) (bit : B → Bool)
    (pos neg : F) (collision : h pos = h neg) :
    bit (h pos) = false ∨ bit (h neg) = true := by
  cases hv : bit (h pos)
  · exact Or.inl rfl
  · exact Or.inr (by simpa [collision] using hv)

theorem pure_bucket_classifier {F B : Type} (h : F → B)
    (sat : F → Prop) (label : B → Bool)
    (pos : ∀ f, sat f → label (h f) = true)
    (neg : ∀ f, ¬sat f → label (h f) = false) :
    ∀ f, sat f ↔ label (h f) = true := by
  classical
  intro f
  constructor
  · exact pos f
  · intro ht
    by_cases hs : sat f
    · exact hs
    · have hf := neg f hs
      rw [ht] at hf
      contradiction

#print axioms guarded_win
#print axioms decoder_search
#print axioms mixed_bucket_refutes
#print axioms pure_bucket_classifier
