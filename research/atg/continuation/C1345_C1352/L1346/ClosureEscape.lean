/- Logical support only: no formalization of the actual native scheduler,
   term hull, universal theory, compactness, or Herbrand theorem. -/
theorem old_or_new_positive {F W : Type}
    (oldF newF : F → Prop) (oldW newW : W → Prop)
    (V : F → W → Prop) (NO : F → Prop)
    (noOldMiss : ∀ f w, oldF f → oldW w → V f w → ¬ NO f)
    (f : F) (w : W) (hf : newF f) (hw : newW w)
    (hv : V f w) (hn : NO f) :
    (oldF f ∧ (∀ a, oldW a → ¬ V f a) ∧ newW w ∧ V f w) ∨
      (newF f ∧ ¬ oldF f) := by
  classical
  by_cases hold : oldF f
  · left
    refine ⟨hold, ?_, hw, hv⟩
    intro a ha hva
    exact noOldMiss f a hold ha hva hn
  · exact Or.inr ⟨hf,hold⟩

theorem two_coverage_exclusions {F W : Type}
    (NO : F → Prop) (V : F → W → Prop)
    (hard : F → Prop) (easy : F → Prop)
    (hc : ∀ f w, hard f → V f w → ¬ NO f)
    (ec : ∀ f, easy f → ¬ NO f)
    (f : F) (w : W) (hv : V f w) (hn : NO f) :
    ¬ hard f ∧ ¬ easy f := by
  constructor
  · intro h
    exact hc f w h hv hn
  · intro h
    exact ec f h hn

theorem honest_record_forces_negative_diagram_violation
    {J W Z : Type} (R : Z → Prop) (V : J → W → Prop)
    (z : Z) (hr : R z)
    (extract : ∀ x, R x → ∃ j w, V j w)
    (negative : ∀ j w, ¬ V j w) : False := by
  obtain ⟨j,w,hv⟩ := extract z hr
  exact negative j w hv

#print axioms old_or_new_positive
#print axioms two_coverage_exclusions
#print axioms honest_record_forces_negative_diagram_violation
