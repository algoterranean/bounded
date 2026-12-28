import Std

-- Abstract profile coverage: the full profile or a matching coatom suffices.
theorem profile_cover {P : Type} (B : P → Prop) (v top : P)
    (coatom : P → Prop)
    (accepted : B v)
    (covered : v = top ∨ ∃ c, coatom c ∧ (B v → B c)) :
    B top ∨ ∃ c, coatom c ∧ B c := by
  rcases covered with h | ⟨c,hc,ht⟩
  · left
    simpa [h] using accepted
  · exact Or.inr ⟨c,hc,ht accepted⟩

-- On a negative bank the all-one profile is absent.
theorem negative_profile_cover {P : Type} (B : P → Prop) (v top : P)
    (coatom : P → Prop)
    (negative : v ≠ top) (accepted : B v)
    (covered : v = top ∨ ∃ c, coatom c ∧ (B v → B c)) :
    ∃ c, coatom c ∧ B c := by
  rcases covered with h | ⟨c,hc,ht⟩
  · exact False.elim (negative h)
  · exact ⟨c,hc,ht accepted⟩

-- Given the explicit profile path construction, a descending edge
-- exists away from each zero coordinate. Apply it twice.
theorem two_distinct_decreases {I : Type} (zero bad : I → Prop)
    (hasZero : ∃ j, zero j)
    (path : ∀ j, zero j → ∃ a, zero a ∧ bad a ∧ a ≠ j) :
    ∃ a b, bad a ∧ bad b ∧ b ≠ a := by
  obtain ⟨j,hj⟩ := hasZero
  obtain ⟨a,ha,hbadA,_⟩ := path j hj
  obtain ⟨b,_,hbadB,hne⟩ := path a ha
  exact ⟨a,b,hbadA,hbadB,hne⟩

theorem two_decreases_not_single_exception {I : Type} (bad : I → Prop)
    (a b : I) (ha : bad a) (hb : bad b) (hne : b ≠ a) :
    ¬ ∃ c, ∀ i, bad i → i = c := by
  intro ⟨c,h⟩
  exact hne ((h b hb).trans (h a ha).symm)

#print axioms profile_cover
#print axioms negative_profile_cover
#print axioms two_distinct_decreases
#print axioms two_decreases_not_single_exception
