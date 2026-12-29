import Std
namespace Z1734

/-- A verified local map into the hidden target locks negativity. -/
theorem rel_negative {F W J : Type}
    (Val : F → W → Prop) (VJ : J → Prop) (R : F → Prop)
    (transport : ∀ f w, R f → Val f w → ∃ j, VJ j)
    (homit : ¬∃ j, VJ j) (f : F) (hr : R f) : ¬∃ w, Val f w := by
  intro h
  obtain ⟨w,hw⟩ := h
  exact homit (transport f w hr hw)

theorem prefix_sound {F C W J : Type}
    (Val : F → W → Prop) (Sig : F → C → Prop) (VJ : J → Prop)
    (queries : List F) (R : F → Prop)
    (issued : ∀ f c, Sig f c → f ∈ queries)
    (onlyRel : ∀ f ∈ queries, R f)
    (transport : ∀ f w, R f → Val f w → ∃ j, VJ j)
    (hidden : ¬∃ j, VJ j) :
    ∀ f c, Sig f c → ¬∃ w, Val f w := by
  intro f c hc
  exact rel_negative Val VJ R transport hidden f (onlyRel f (issued f c hc))

/-- Model-specific signature acceptance equals actual relative-proof coverage. -/
theorem closure_exact {F C T : Type}
    (Sig : F → C → Prop) (Rel : F → T → Prop)
    (forward : ∀ f c, Sig f c → ∃ t, Rel f t)
    (backward : ∀ f t, Rel f t → ∃ c, Sig f c)
    (f : F) : (∃ c, Sig f c) ↔ ∃ t, Rel f t := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := h
    exact forward f c hc
  · intro h
    obtain ⟨t,ht⟩ := h
    exact backward f t ht

theorem forbidden_message {F C W J : Type}
    (Val : F → W → Prop) (Sig : F → C → Prop)
    (VJ : J → Prop) (p0 : F) (w0 : W)
    (hval : Val p0 w0)
    (project : ∀ j, VJ j → ∃ c, Sig p0 c)
    (safe : ∀ f c, Sig f c → ¬∃ w, Val f w) :
    ¬∃ j, VJ j := by
  intro h
  obtain ⟨j,hj⟩ := h
  obtain ⟨c,hc⟩ := project j hj
  exact safe p0 c hc ⟨w0,hval⟩

#print axioms rel_negative
#print axioms prefix_sound
#print axioms closure_exact
#print axioms forbidden_message
end Z1734
