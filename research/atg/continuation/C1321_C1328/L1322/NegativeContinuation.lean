/- Logical skeleton: not a formalization of LPV, Herbrand proof extraction,
   source totality proof, actual native record length or staged compiler. -/
theorem negative_totality_alternatives {S W Z : Type}
    (B : S → Prop) (V : S → W → Prop) (R : S → Z → Prop)
    (cond : ∀ s, B s → (∀ w, ¬ V s w) → ∃ z, R s z)
    (s : S) (guard : B s) :
    (∃ w, V s w) ∨ (∃ z, R s z) := by
  classical
  by_cases h : ∃ w, V s w
  · exact Or.inl h
  · right
    exact cond s guard (fun w hw => h ⟨w, hw⟩)

theorem finite_alternative_witness {I W Z : Type}
    (V : W → Prop) (R : Z → Prop) (w : I → W) (z : I → Z)
    (available : ∃ i, V (w i) ∨ R (z i))
    (recordTooLong : ∀ i, ¬ R (z i)) :
    ∃ i, V (w i) := by
  obtain ⟨i, hi⟩ := available
  cases hi with
  | inl hv => exact ⟨i, hv⟩
  | inr hr => exact False.elim (recordTooLong i hr)

theorem finite_alternatives_impossible_on_unsat {I W Z : Type}
    (V : W → Prop) (R : Z → Prop) (w : I → W) (z : I → Z)
    (unsat : ∀ x, ¬ V x) (recordTooLong : ∀ i, ¬ R (z i)) :
    ¬ ∃ i, V (w i) ∨ R (z i) := by
  intro h
  obtain ⟨i, hi⟩ := finite_alternative_witness V R w z h recordTooLong
  exact unsat (w i) hi

#print axioms negative_totality_alternatives
#print axioms finite_alternative_witness
#print axioms finite_alternatives_impossible_on_unsat
