import Std
namespace Z1718

/-- Conditional local proof is safe if all its premises are true. -/
theorem local_case {W P J : Type} (Val : W → Prop) (Prem : P → W → Prop)
    (Target : J → Prop) (T : W → J)
    (localProof : ∀ w, Val w → (∀ i, Prem i w) → Target (T w))
    (w : W) (hw : Val w) :
    Target (T w) ∨ ∃ i, ¬ Prem i w := by
  classical
  by_cases h : ∀ i, Prem i w
  · exact Or.inl (localProof w hw h)
  · exact Or.inr (Classical.not_forall.mp h)

/-- Well-founded same-target descent, with no cyclic self-support. -/
theorem descend_sound {W : Type} (V : Nat → W → Prop) (J : Prop)
    (step : ∀ i w, V i w → J ∨ ∃ j, j < i ∧ ∃ v, V j v)
    (i : Nat) (w : W) (h : V i w) : J := by
  induction i using Nat.strongRecOn generalizing w with
  | ind i ih =>
    rcases step i w h with hJ | ⟨j,hji,v,hv⟩
    · exact hJ
    · exact ih j hji v hv

theorem omitted_target {W : Type} (V : Nat → W → Prop) (J : Prop)
    (step : ∀ i w, V i w → J ∨ ∃ j, j < i ∧ ∃ v, V j v)
    (neg : ¬ J) (i : Nat) : ¬∃ w, V i w := by
  intro h
  obtain ⟨w,hw⟩ := h
  exact neg (descend_sound V J step i w hw)

theorem old_negative_lock {F C W : Type} (Sat : F → W → Prop)
    (R : F → C → Prop) (safe : ∀ f c, R f c → ¬∃ w, Sat f w)
    (f : F) (c : C) (hc : R f c) : ¬∃ w, Sat f w :=
  safe f c hc

#print axioms local_case
#print axioms descend_sound
#print axioms omitted_target
#print axioms old_negative_lock
end Z1718
