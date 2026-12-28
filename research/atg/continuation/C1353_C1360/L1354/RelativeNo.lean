/- Abstract failure-transfer support, not an LPV or native compiler formalization. -/
theorem relative_negative_in_omitted_tail {F W G : Type}
    (B : F → Prop) (V : F → W → Prop) (FutureValid : G → Prop)
    (P : F → W → G)
    (transfer : ∀ f w, B f → V f w → FutureValid (P f w))
    (omitted : ∀ g, ¬ FutureValid g)
    (f : F) (hb : B f) : ∀ w, ¬ V f w := by
  intro w hv
  exact omitted (P f w) (transfer f w hb hv)

theorem relative_failure_is_future {F W G : Type}
    (B : F → Prop) (V : F → W → Prop) (FutureValid : G → Prop)
    (P : F → W → G)
    (transfer : ∀ f w, B f → V f w → FutureValid (P f w))
    (f : F) (w : W) (hb : B f) (hv : V f w) :
    ∃ g, FutureValid g :=
  ⟨P f w, transfer f w hb hv⟩

theorem only_uncovered_bad {F W : Type}
    (B : F → Prop) (V : F → W → Prop) (f : F) (w : W)
    (relativeNo : ∀ x y, B x → ¬ V x y) (hw : V f w) :
    ¬ B f := by
  intro hb
  exact relativeNo f w hb hw

#print axioms relative_negative_in_omitted_tail
#print axioms relative_failure_is_future
#print axioms only_uncovered_bad
