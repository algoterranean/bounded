import Std
namespace ATG.Fixed1698
/-- A bounded soundness certificate plus an actual accepting computation
is an absolute refutation certificate for its input. -/
theorem slice_sound {F W R : Type} (Val : F → W → Prop)
    (Accept : F → R → Prop)
    (Safe : ∀ f w r, ¬(Val f w ∧ Accept f r))
    (f : F) (r : R) (hr : Accept f r) :
    ¬∃ w,Val f w := by
  rintro ⟨w,hw⟩
  exact Safe f w r ⟨hw,hr⟩
/-- If every fixed checked proof package is omitted, a represented
accepting trace forces omission of its finite soundness proof. -/
theorem omitted_slice {P R : Type} (Proof : P → Prop)
    (Accept : R → Prop) (Package : P → R → Prop)
    (build : ∀ p r, Proof p → Accept r → Package p r)
    (omitted : ∀ p r,¬Package p r) (r : R) (hr : Accept r) :
    ∀ p,¬Proof p := by
  intro p hp
  exact omitted p r (build p r hp hr)
/-- Safe bounded completion is the exact positive/accept dichotomy. -/
theorem safe_complete {F W R : Type} (Val : F → W → Prop)
    (Accept : F → R → Prop)
    (Safe : ∀ f w r, ¬(Val f w ∧ Accept f r))
    (Cover : ∀ f,(∃ w,Val f w) ∨ (∃ r,Accept f r)) :
    ∀ f,(¬∃ w,Val f w) ↔ ∃ r,Accept f r := by
  intro f
  constructor
  · intro h
    rcases Cover f with hs|ha
    · exact False.elim (h hs)
    · exact ha
  · rintro ⟨r,hr⟩
    exact slice_sound Val Accept Safe f r hr
#print axioms slice_sound
#print axioms omitted_slice
#print axioms safe_complete
end ATG.Fixed1698
