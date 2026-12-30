import Std

theorem chooseUnit (bit : Bool) :
    (bit = true ∧ bit = true) ∨ (bit = false ∧ bit = false) := by
  cases bit <;> simp

theorem twoRound (parentSat : Prop)
    (child0 child1 : Prop)
    (h : parentSat → child0 ∨ child1)
    (hp : ¬ parentSat ∨ parentSat) :
    ¬parentSat ∨ child0 ∨ child1 := by
  rcases hp with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (h h1)

theorem selectorHard (sat parentChosen : Prop)
    (hpos : sat → ¬parentChosen)
    (hneg : ¬sat → parentChosen) :
    parentChosen ↔ ¬sat := by
  constructor
  · intro h hsat
    exact hpos hsat h
  · exact hneg

#print axioms selectorHard

theorem twoReplyFailure {Z : Type} (P : Z → Prop) (C : Bool → Z → Prop)
    (choose : Z → Bool)
    (h : ∀ z, P z → ∀ z', ¬ C (choose z) z') :
    ∀ z z', ¬ (P z ∧ C (choose z) z') := by
  intro z z' hc
  exact h z hc.1 z' hc.2
#print axioms twoReplyFailure
