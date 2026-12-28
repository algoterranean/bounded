import Std

def pass (yes invalid witness : Bool) : Prop :=
  if yes then witness = true else invalid = true

theorem verdict_independent_exact (invalid witness : Bool) :
    (∀ yes, pass yes invalid witness) ↔ invalid = true ∧ witness = true := by
  constructor
  · intro h
    exact ⟨h false,h true⟩
  · intro ⟨hi,hw⟩ b
    cases b <;> assumption

theorem terminal_disj_cover {I W : Type} (valid : I → W → Prop)
    (invalid : I → Prop) (verdict : I → Bool)
    (cover : ∃ i a, invalid i ∧ valid i a) :
    ∃ i, if verdict i then ∃ a, valid i a else invalid i := by
  obtain ⟨i,a,hi,ha⟩ := cover
  refine ⟨i,?_⟩
  cases h : verdict i
  · simpa [h] using hi
  · simp
    exact ⟨a,ha⟩

theorem opposite_challenge_completion {W : Type} (Val : W → Prop)
    (bad good : W) (hbad : ¬Val bad) (hgood : Val good) (verdict : Bool) :
    if verdict then ∃ a, Val a else ¬Val bad := by
  cases verdict
  · exact hbad
  · exact ⟨good,hgood⟩

theorem disjunction_guards_negative {W I A : Type}
    (source : W → Prop) (target : I → A → Prop)
    (guard : ∀ i, ¬ ∃ a, target i a)
    (transport : ∀ w, source w → ∃ i a, target i a) :
    ¬ ∃ w, source w := by
  intro ⟨w,hw⟩
  obtain ⟨i,a,ha⟩ := transport w hw
  exact guard i ⟨a,ha⟩

#print axioms verdict_independent_exact
#print axioms terminal_disj_cover
#print axioms opposite_challenge_completion
#print axioms disjunction_guards_negative
