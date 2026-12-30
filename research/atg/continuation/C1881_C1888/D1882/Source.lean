import Std
namespace D1882

-- A query's actual source verdict is fixed by its first raw key.
theorem repeated_high_required (small valid firstValid sameAsFirst accepted : Prop)
    [Decidable small] [Decidable firstValid] [Decidable sameAsFirst]
    (short : small → accepted ∨ ¬valid)
    (first : ¬sameAsFirst → (valid → accepted))
    (cached : sameAsFirst → firstValid → accepted)
    (failure : valid ∧ ¬accepted) :
    ¬small ∧ sameAsFirst ∧ ¬firstValid := by
  have hshort : ¬small := by
    intro hs
    cases short hs with
    | inl ha => exact failure.2 ha
    | inr hv => exact hv failure.1
  have hsame : sameAsFirst := by
    by_cases h : sameAsFirst
    · exact h
    · exact False.elim (failure.2 (first h failure.1))
  exact ⟨hshort, hsame, fun h => failure.2 (cached hsame h)⟩

theorem two_round_short_first (F1 F2 : α) (small : α → Prop)
    (hshort : small F1) (hnotSmall : ¬small F2) : F2 ≠ F1 := by
  intro he
  exact hnotSmall (he.symm ▸ hshort)

theorem all_fixed_vs_exists_internal (fixed : Nat → Prop)
    (extra : Prop) (D : Prop)
    (h : extra → D) (allFixed : ∀ k, fixed k) :
    extra → D ∧ ∀ k, fixed k := by
  intro he
  exact ⟨h he, allFixed⟩

-- The proved unary-to-binary implication only transports negations in this direction.
theorem one_way_degree_polarity (U B : Prop) (h : U → B) : ¬B → ¬U := by
  intro hn hu
  exact hn (h hu)

#print axioms repeated_high_required
#print axioms two_round_short_first
#print axioms all_fixed_vs_exists_internal
#print axioms one_way_degree_polarity
end D1882
