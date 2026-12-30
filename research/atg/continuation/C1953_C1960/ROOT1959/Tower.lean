import Std
namespace Tower

theorem bounded_exists {A : Type} (In : A → Prop) (Guard : A → Prop)
    (TruthM TruthA : A → Prop)
    (retrieval : (∃ x, Guard x ∧ TruthA x) →
      ∃ x, In x ∧ Guard x ∧ TruthA x)
    (reflect : ∀ x, In x → (TruthM x ↔ TruthA x)) :
    (∃ x, In x ∧ Guard x ∧ TruthM x) ↔ ∃ x, Guard x ∧ TruthA x := by
  constructor
  · intro h
    obtain ⟨x,hx,hg,ht⟩ := h
    exact ⟨x,hg,(reflect x hx).mp ht⟩
  · intro h
    obtain ⟨x,hx,hg,ht⟩ := retrieval h
    exact ⟨x,hx,hg,(reflect x hx).mpr ht⟩

theorem uniform_record {F W Z : Type} (Small : F → W → Prop)
    (Q : F → W → Z → Prop) (size : Z → Nat) (B : Nat)
    (total : ∀ f w, ∃ z, Q f w z)
    (canonical : ∀ f w z, Small f w → Q f w z → ∃ z', Q f w z' ∧ size z' ≤ B) :
    ∀ f w, Small f w → ∃ z, Q f w z ∧ size z ≤ B := by
  intro f w hs
  obtain ⟨z,hz⟩ := total f w
  exact canonical f w z hs hz

theorem hull_witness {F W Z : Type}
    (InF : F → Prop) (InW : W → Prop) (InZ : Z → Prop)
    (Q : F → W → Z → Prop)
    (BoundF : F → Nat → Prop) (BoundW : W → Nat → Prop) (BoundZ : Z → Nat → Prop)
    (capture : ∀ f w, InF f → InW w → ∃ k, BoundF f k ∧ BoundW w k)
    (window : ∀ k f w, BoundF f k → BoundW w k → ∃ j z, BoundZ z j ∧ Q f w z)
    (cut : ∀ j z, BoundZ z j → InZ z) :
    ∀ f w, InF f → InW w → ∃ z, InZ z ∧ Q f w z := by
  intro f w hf hw
  obtain ⟨k,hf',hw'⟩ := capture f w hf hw
  obtain ⟨j,z,hz,hq⟩ := window k f w hf' hw'
  exact ⟨z,cut j z hz,hq⟩

theorem prefix_verdict {F : Type} (Sat : F → Prop) (Rep : F → Prop)
    (Out : F → Bool)
    (yesSound : ∀ f, Rep f → Out f = true → Sat f)
    (noSound : ∀ f, Rep f → Out f = false → ¬ Sat f) :
    ∀ f, Rep f → (Out f = true ↔ Sat f) := by
  intro f hf
  constructor
  · exact yesSound f hf
  · intro hs
    cases h : Out f with
    | false => exact False.elim (noSound f hf h hs)
    | true => rfl

theorem verified_enumeration {E Y X : Type}
    (good : E → Prop) (candidates : List E) (run : E → Y → X) (valid : Y → X → Prop)
    (contains : ∃ e ∈ candidates, good e)
    (complete : ∀ e, good e → ∀ y, valid y (run e y)) :
    ∀ y, ∃ e ∈ candidates, valid y (run e y) := by
  intro y
  obtain ⟨e,he,hg⟩ := contains
  exact ⟨e,he,complete e hg y⟩

#print axioms bounded_exists
#print axioms uniform_record
#print axioms hull_witness
#print axioms prefix_verdict
#print axioms verified_enumeration
end Tower
