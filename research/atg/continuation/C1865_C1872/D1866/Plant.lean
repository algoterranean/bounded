import Std

namespace D1866

def swap [DecidableEq α] (a b : α) (x : α) : α :=
  if x = a then b else if x = b then a else x

theorem swap_involutive [DecidableEq α] (a b x : α) :
    swap a b (swap a b x) = x := by
  unfold swap
  by_cases hab : a = b
  · subst b
    by_cases hxa : x = a <;> simp [hxa]
  · by_cases hxa : x = a
    · subst x
      simp [Ne.symm hab]
    · by_cases hxb : x = b
      · subst x
        simp [Ne.symm hab]
      · simp [hxa, hxb]

theorem swap_fixes [DecidableEq α] (a b x : α) (h₁ : x ≠ a) (h₂ : x ≠ b) :
    swap a b x = x := by simp [swap, h₁, h₂]

theorem swap_injective [DecidableEq α] (a b : α) :
    Function.Injective (swap a b) := by
  intro x y h
  have h' := congrArg (swap a b) h
  simpa [swap_involutive] using h'

theorem plant_preserves_old [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (old new : α) (targetOld targetNew : β)
    (hne : old ≠ new) (ht : targetOld ≠ targetNew) (ho : f old = targetOld) :
    swap (f new) targetNew (f old) = targetOld := by
  rw [ho]
  apply swap_fixes
  · intro h
    exact hne (hf (ho.trans h))
  · exact ht

theorem plant_new [DecidableEq β] (f : α → β) (new : α) (target : β) :
    swap (f new) target (f new) = target := by simp [swap]

-- Exact per-input success identity for any inverter with its coins fixed.
theorem inversion_event (f : α → β) (σ : β → γ) (hσ : Function.Injective σ)
    (a : γ → α) (x : α) :
    (σ (f (a (σ (f x)))) = σ (f x)) ↔
      (f (a (σ (f x))) = f x) := by
  exact ⟨fun h => hσ h, congrArg σ⟩

#print axioms swap_involutive
#print axioms swap_fixes
#print axioms swap_injective
#print axioms plant_preserves_old
#print axioms plant_new
#print axioms inversion_event
end D1866
