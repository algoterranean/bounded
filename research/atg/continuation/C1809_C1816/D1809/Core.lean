import Std

theorem component_safety {F C W U : Type}
    (Member : F → C → Prop) (ValF : F → W → Prop) (ValC : C → U → Prop)
    (Neg : C → Prop)
    (proj : ∀ f c w, Member f c → ValF f w → ∃ u, ValC c u)
    (safe : ∀ c u, Neg c → ¬ ValC c u)
    (f : F) (c : C) (mem : Member f c) (neg : Neg c) :
    ∀ w, ¬ValF f w := by
  intro w hv
  obtain ⟨u,hu⟩ := proj f c w mem hv
  exact safe c u neg hu

theorem component_copy {I K U : Type} (key : I → K) (wit : K → U)
    (Valid : K → U → Prop) (h : ∀ i : I, Valid (key i) (wit (key i))) :
    ∀ i, ∃ u, Valid (key i) u := by
  intro i
  exact ⟨wit (key i),h i⟩

theorem aliases_same_token {F K T : Type} (core : F → K)
    (accept : K → T → Prop) (f g : F) (h : core f = core g) (t : T) :
    accept (core f) t ↔ accept (core g) t := by rw [h]

#print axioms component_safety
#print axioms component_copy
#print axioms aliases_same_token
