import Std

namespace A1306

def safe (yes valid : Bool) : Prop := yes = true ∨ valid = false

def firstYes (current prospective : Bool) : Bool := current || prospective

theorem first_safe (current prospective : Bool) :
    safe (firstYes current prospective) current := by
  cases current <;> simp [safe, firstYes]

theorem repeated_safe (current prospective actual : Bool)
    (h : firstYes current prospective = false →
      actual = true → prospective = true) :
    safe (firstYes current prospective) actual := by
  cases hy : firstYes current prospective with
  | true => exact Or.inl rfl
  | false =>
    apply Or.inr
    cases ha : actual with
    | false => rfl
    | true =>
      have hp := h hy ha
      simp [firstYes, hp] at hy

theorem two_round_safe (current prospective actual same : Bool)
    (h : firstYes current prospective = false →
      same = true → actual = true → prospective = true) :
    safe (firstYes current prospective) current ∧
    safe (if same then firstYes current prospective else actual) actual := by
  refine ⟨first_safe _ _, ?_⟩
  cases hs : same with
  | false =>
    cases actual <;> simp [safe]
  | true =>
    simp only [ite_true]
    exact repeated_safe _ _ _ (fun hy ha => h hy hs ha)

#print axioms first_safe
#print axioms repeated_safe
#print axioms two_round_safe

end A1306
