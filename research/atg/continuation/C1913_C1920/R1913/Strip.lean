import Std
namespace R1913

theorem safeIssued {F W : Type} (val : F → W → Prop)
    (old hidden current : F → Prop)
    (oldSafe : ∀ f, old f → ∀ w, ¬val f w)
    (hiddenAbsent : ∀ f, ¬hidden f)
    (currentSafe : ∀ f, current f → ∀ w, ¬val f w)
    (accepted : F → Prop)
    (confined : ∀ f, accepted f → old f ∨ hidden f ∨ current f) :
    ∀ f, accepted f → ∀ w, ¬val f w := by
  intro f hf w hw
  rcases confined f hf with ho | hh | hc
  · exact oldSafe f ho w hw
  · exact hiddenAbsent f hh
  · exact currentSafe f hc w hw

-- Later-visible computations factor through the single retained short witness.
theorem factorRange {W R State : Type}
    (later : W → State) (out : State → R) (r : R)
    (excluded : ∀ w, out (later w) ≠ r) :
    ¬∃ w, out (later w) = r := by
  intro h
  obtain ⟨w,hw⟩ := h
  exact excluded w hw

-- Stability is against all admissible composed plans, including any later finite history.
theorem omitStable {P W : Type} (admissible : P → Prop) (produce : P → W)
    (val : W → Prop) (hOmit : ∀ p, admissible p → ¬val (produce p))
    (laterPlan : P) (hplan : admissible laterPlan) :
    ¬val (produce laterPlan) := hOmit laterPlan hplan

theorem minimumFromLess {W C : Type} (val : W → Prop) (smaller : W → W → Prop)
    (negativeLess : W → C → Prop)
    (safe : ∀ w c, negativeLess w c → ∀ z, val z → ¬smaller z w)
    (w : W) (hw : val w) (c : C) (hc : negativeLess w c) :
    val w ∧ ∀ z, val z → ¬smaller z w := ⟨hw, safe w c hc⟩

#print axioms safeIssued
#print axioms factorRange
#print axioms omitStable
#print axioms minimumFromLess
end R1913
