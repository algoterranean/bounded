import Std

theorem resolutionSound (a c b : Prop) (h1 : a ∨ c) (h2 : ¬a ∨ b) :
    c ∨ b := by
  rcases h1 with ha | hc
  · rcases h2 with hn | hb
    · exact False.elim (hn ha)
    · exact Or.inr hb
  · exact Or.inl hc

theorem freshAnd (a b : Bool) :
    let z := a && b
    ((!z) || a) = true ∧ ((!z) || b) = true ∧
      (z || (!a) || (!b)) = true := by
  cases a <;> cases b <;> decide

theorem omittedTransport {W I V : Type}
    (Valid : W → Prop) (Omitted : I → Prop) (BaseValid : I → V → Prop)
    (Gen : W → I × V)
    (h : ∀ w, Valid w → Omitted (Gen w).1 ∧ BaseValid (Gen w).1 (Gen w).2)
    (protect : ∀ i v, Omitted i → ¬BaseValid i v) :
    ∀ w, ¬Valid w := by
  intro w hw
  have a := h w hw
  exact protect _ _ a.1 a.2

theorem repeatedNO {W : Type} (Valid : W → Prop)
    (h : ∀ w, ¬Valid w) : ∀ w1 w2, ¬Valid w1 ∧ ¬Valid w2 := by
  intro w1 w2
  exact ⟨h w1,h w2⟩

#print axioms resolutionSound
#print axioms omittedTransport
