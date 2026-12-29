import Std
namespace Menu

theorem cover_forces_negative {W E Z : Type}
    (Val : W → Prop) (Q : E → W → Z → Prop)
    (es : List E)
    (dummy : W)
    (dummyNeg : ∀ e, e ∈ es → ∃ z, Q e dummy z ∧ ∀ w z', Q e w z' → ¬ Val w)
    (disjunction : ∀ w, ∃ e z, Q e w z)
    (covered : ∀ w, ∃ e z, e ∈ es ∧ Q e w z) :
    ∀ w, ¬ Val w := by
  intro w
  obtain ⟨e,z,he,hq⟩ := covered w
  obtain ⟨_,_,h⟩ := dummyNeg e he
  exact h w z hq

theorem one_code_negative {W Z : Type}
    (Val : W → Prop) (Q : W → Z → Prop)
    (w0 : W)
    (all : ∀ w, ∃ z, Q w z)
    (agreement : ∀ z, Q w0 z → ∀ w z', Q w z' → ¬ Val w) :
    ∀ w, ¬ Val w := by
  intro w
  obtain ⟨z0,h0⟩ := all w0
  obtain ⟨z,h⟩ := all w
  exact agreement z0 h0 w z h

def twoCode (Val : Bool → Bool) (yes w : Bool) : Prop :=
  if yes then Val w = true else Val w = false

theorem two_code_weaker (Val : Bool → Bool) :
    ∀ w, ∃ yes, twoCode Val yes w := by
  intro w
  refine ⟨Val w, ?_⟩
  unfold twoCode
  cases h : Val w <;> simp [h]

theorem no_yes_dummy : ¬ twoCode (fun _ => false) true false := by
  simp [twoCode]

theorem finite_cover_cases {W E Z : Type}
    (Val : W → Prop) (Q : E → W → Z → Prop)
    (good : E → Prop)
    (covers : ∀ w, ∃ e z, good e ∧ Q e w z)
    (sound : ∀ e w z, good e → Q e w z → ¬ Val w) :
    ∀ w, ¬ Val w := by
  intro w
  obtain ⟨e,z,hg,hq⟩ := covers w
  exact sound e w z hg hq

#print axioms cover_forces_negative
#print axioms one_code_negative
#print axioms two_code_weaker
#print axioms no_yes_dummy
#print axioms finite_cover_cases
end Menu
