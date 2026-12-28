/- Finite propositional proof skeleton. Not an object-PV formalization,
   native record constructor, or proof of the gap-family hypothesis. -/
theorem guard_lifts_winning {P S T : Prop} (wins : S)
    (active : P → (S → T)) : ¬ P ∨ T := by
  classical
  by_cases h : P
  · exact Or.inr (active h wins)
  · exact Or.inl h

theorem sole_failure_indispensable {I : Type} (bad : I → Prop)
    (j : I) (only : ∀ i, bad i → i = j)
    (support : I → Prop)
    (valid : ∃ i, support i ∧ bad i) : support j := by
  obtain ⟨i, hi, hb⟩ := valid
  have e := only i hb
  exact e ▸ hi

theorem no_deleted_prefix {I X : Type} (bad : X → I → Prop)
    (support : I → Prop)
    (valid : ∀ x, ∃ i, support i ∧ bad x i)
    (j : I)
    (indispensability : ∃ x, ∀ i, bad x i → i = j) :
    support j := by
  obtain ⟨x, h⟩ := indispensability
  exact sole_failure_indispensable (bad x) j h support (valid x)

#print axioms guard_lifts_winning
#print axioms sole_failure_indispensable
#print axioms no_deleted_prefix
