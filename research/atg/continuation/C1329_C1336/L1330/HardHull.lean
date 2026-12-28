/- Logical support only. Not a formalization of ultrapowers, T_iter bounds,
   exact native machine simulation, or original checker. -/
theorem represented_record_absent {W Z : Type}
    (V : W → Prop) (R YES NO : Z → Prop)
    (inW : W → Prop) (inZ : Z → Prop)
    (extract : Z → W)
    (noWitness : ∀ w, inW w → ¬ V w)
    (yesProjects : ∀ z, inZ z → R z → YES z →
      inW (extract z) ∧ V (extract z))
    (noTooLong : ∀ z, inZ z → R z → NO z → False)
    (status : ∀ z, R z → YES z ∨ NO z) :
    ∀ z, inZ z → ¬ R z := by
  intro z hz hr
  rcases status z hr with hy | hn
  · obtain ⟨hw,hv⟩ := yesProjects z hz hr hy
    exact noWitness (extract z) hw hv
  · exact noTooLong z hz hr hn

theorem positive_adapter {F W Z : Type}
    (inF : F → Prop) (inW : W → Prop) (inZ : Z → Prop)
    (V : F → W → Prop) (R YES : F → Z → Prop)
    (record : F → W → Z)
    (construct : ∀ f w, inF f → inW w → V f w →
      inZ (record f w) ∧ R f (record f w) ∧ YES f (record f w)) :
    ∀ f w, inF f → inW w → V f w →
      ∃ z, inZ z ∧ R f z ∧ YES f z := by
  intro f w hf hw hv
  exact ⟨record f w, construct f w hf hw hv⟩

theorem hard_projection_transport {A B : Type}
    (V : A → Prop) (Aug : B → Prop)
    (proj : B → A) (find : B)
    (noValid : ∀ v, ¬ V v)
    (projects : ∀ b, Aug b → V (proj b)) :
    ¬ Aug find := by
  intro h
  exact noValid (proj find) (projects find h)

#print axioms represented_record_absent
#print axioms positive_adapter
#print axioms hard_projection_transport
