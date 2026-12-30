import Std

-- Elementary projection gives all old elements in the one-parameter hull.
theorem projected_old_subset {Old New I : Type} (embed : Old → New)
    (proj : I → New) (hull : New → Prop)
    (covers : ∀ x, ∃ i, proj i = embed x)
    (closed : ∀ i, hull (proj i)) :
    ∀ x, hull (embed x) := by
  intro x
  obtain ⟨i,hi⟩ := covers x
  simpa [hi] using closed i

theorem literal_table_too_short {W : Type} (len : W → Nat)
    (payload target : W) (listed : W → Prop)
    (entryBound : ∀ x, listed x → len x ≤ len payload)
    (long : len payload < len target) :
    ¬ listed target := fun h => Nat.not_le_of_gt long (entryBound target h)

-- The checked syntactic refutation transform is the explicit missing interface;
-- once available, no represented refutation of the hard anchor excludes a
-- genuine counterexample to a checked witness transport.
theorem relative_guard_sound {W P : Type}
    (source dest : W → Prop) (t : W → W)
    (proofAnchor : P → Prop)
    (noProof : ¬ ∃ p, proofAnchor p)
    (noDest : ¬ ∃ w, dest w)
    (transform : ∀ w, source w → ¬ dest (t w) → ∃ p, proofAnchor p) :
    ¬ ∃ w, source w := by
  intro ⟨w,hw⟩
  apply noProof
  exact transform w hw (fun h => noDest ⟨t w,h⟩)

theorem truthful_table_positive {I W : Type}
    (valid : I → W → Prop) (stored : I → W) (yes : I → Prop)
    (truthful : ∀ i, yes i → valid i (stored i)) :
    ∀ i, yes i → ∃ w, valid i w := by
  intro i hi
  exact ⟨stored i,truthful i hi⟩

#print axioms projected_old_subset
#print axioms literal_table_too_short
#print axioms relative_guard_sound
#print axioms truthful_table_positive
