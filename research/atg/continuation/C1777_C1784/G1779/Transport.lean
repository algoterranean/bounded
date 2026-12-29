import Lean
namespace G1779
theorem finiteEscape (R L : Nat → Prop)
    (step : ∀ i, R i → L i ∨ ∃ j, j < i ∧ R j)
    (i : Nat) (h : R i) : ∃ j, L j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases step i h with hl | ⟨j, hj, hr⟩
    · exact ⟨i, hl⟩
    · exact ih j hj hr

theorem acceptedImpossible (R L : Nat → Prop)
    (step : ∀ i, R i → L i ∨ ∃ j, j < i ∧ R j)
    (safe : ∀ i, ¬ L i)
    (i : Nat) : ¬ R i := by
  intro h
  obtain ⟨j, hj⟩ := finiteEscape R L step i h
  exact safe j hj

theorem rejectRowEscape {α β : Type} (A : α → Prop)
    (localReject : α → Prop) (childReject : α → β → Prop)
    (h : ∀ a, A a → localReject a ∨ ∃ b, childReject a b)
    (a : α) (ha : A a) : localReject a ∨ ∃ b, childReject a b :=
  h a ha

theorem sharedValue {α β : Type} (left right : α → β)
    (v : α) (s : β) (hl : left v = s) (hr : right v = s) :
    left v = right v := hl.trans hr.symm

#print axioms finiteEscape
#print axioms acceptedImpossible
#print axioms rejectRowEscape
#print axioms sharedValue
end G1779
