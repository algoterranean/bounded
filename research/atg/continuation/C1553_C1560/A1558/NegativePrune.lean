import Std

-- A certified mask differs from the true vector if there is no actual passing replay.
theorem collapse_excludes_mask {B : Type} (actual guessed : B) (Pass : Prop)
    (cert : actual = guessed → Pass) (collapse : ¬ Pass) :
    actual ≠ guessed := fun h => collapse (cert h)

-- If the candidate is the only true residual, the vector equals its assigned label.
-- Since that label is excluded, deleting the candidate cannot erase SAT existence.
theorem prune_preserves {I B : Type} (sat : I → Prop) (c : I)
    (actual label : B) (excluded : actual ≠ label)
    (single : sat c → (∀ i, i ≠ c → ¬ sat i) → actual = label) :
    (∃ i, sat i) ↔ ∃ i, i ≠ c ∧ sat i := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hother : ∀ i, i ≠ c → ¬ sat i := by
      intro i hi hs
      exact hn ⟨i, hi, hs⟩
    obtain ⟨i, hi⟩ := h
    by_cases e : i = c
    · subst i
      exact excluded (single hi hother)
    · exact hother i e hi
  · intro ⟨i, _, hs⟩
    exact ⟨i, hs⟩

-- An excluded zero-vector proves some true selected residual.
theorem exclude_zero_has_true {I B : Type} (sat : I → Prop)
    (actual zero : B) (excluded : actual ≠ zero)
    (allFalse : (∀ i, ¬ sat i) → actual = zero) :
    ∃ i, sat i := by
  classical
  apply Classical.byContradiction
  intro hn
  exact excluded (allFalse fun i hi => hn ⟨i, hi⟩)

-- In the negative case, total certificate existence forces a nonzero excluded mask.
theorem negative_total_nonzero {B P : Type} (zero : B)
    (V : B → P → Prop)
    (total : ∃ b p, V b p)
    (sound : ∀ b p, V b p → b ≠ zero) :
    ∃ b p, V b p ∧ b ≠ zero := by
  obtain ⟨b,p,h⟩ := total
  exact ⟨b,p,h,sound b p h⟩

#print axioms collapse_excludes_mask
#print axioms prune_preserves
#print axioms exclude_zero_has_true
#print axioms negative_total_nonzero
