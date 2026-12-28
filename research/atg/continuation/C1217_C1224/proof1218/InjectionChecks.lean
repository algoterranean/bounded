import Std

namespace ATG.C1218

/-- Changing one point to a genuinely absent value. -/
def overwrite {α β : Type} [DecidableEq α] (g : α → β) (a : α) (w : β) :
    α → β := fun x => if x = a then w else g x

theorem overwrite_at {α β : Type} [DecidableEq α] (g : α → β) (a : α) (w : β) :
    overwrite g a w a = w := by simp [overwrite]

theorem overwrite_else {α β : Type} [DecidableEq α] (g : α → β) (a x : α) (w : β)
    (h : x ≠ a) : overwrite g a w x = g x := by simp [overwrite,h]

theorem overwrite_injective {α β : Type} [DecidableEq α]
    (g : α → β) (a : α) (w : β) (hg : ∀ x y, g x = g y → x = y)
    (hw : ∀ x, g x ≠ w) : ∀ x y, overwrite g a w x = overwrite g a w y → x = y := by
  intro x y h
  by_cases hx : x = a
  · by_cases hy : y = a
    · exact hx.trans hy.symm
    · rw [hx,overwrite_at,overwrite_else g a y w hy] at h
      exact False.elim (hw y h.symm)
  · by_cases hy : y = a
    · rw [hy,overwrite_at,overwrite_else g a x w hx] at h
      exact False.elim (hw x h)
    · rw [overwrite_else g a x w hx,overwrite_else g a y w hy] at h
      exact hg x y h

theorem overwrite_preserves_protected {α β : Type} [DecidableEq α]
    (g : α → β) (a : α) (w : β) (P : α → Prop) (ha : ¬ P a) :
    ∀ x, P x → overwrite g a w x = g x := by
  intro x hx
  apply overwrite_else
  intro h
  exact ha (h ▸ hx)

/-- An overwritten value is represented and older protected values survive. -/
theorem overwrite_receipt {α β : Type} [DecidableEq α]
    (g : α → β) (a : α) (w : β) (P : α → Prop) (ha : ¬ P a)
    (hg : ∀ x y, g x = g y → x = y) (hw : ∀ x, g x ≠ w) :
    (∀ x y, overwrite g a w x = overwrite g a w y → x = y) ∧
    (∃ x, overwrite g a w x = w) ∧
    (∀ x, P x → overwrite g a w x = g x) := by
  exact ⟨overwrite_injective g a w hg hw,
    ⟨a,overwrite_at g a w⟩,overwrite_preserves_protected g a w P ha⟩

/-- A word with first bit one escapes the base range, and a diagonal
    coordinate escapes each overwritten value.  Prefix and t reserved
    coordinates are modeled separately here. -/
abbrev StretchWord (t : Nat) := Bool × (Fin t → Bool)

def escape {t : Nat} (row : Fin t → StretchWord t) : StretchWord t :=
  (true, fun i => !((row i).2 i))

theorem escape_base {t : Nat} (row : Fin t → StretchWord t) (x : StretchWord t)
    (hx : x.1 = false) : escape row ≠ x := by
  intro h
  have h' : true = false := (congrArg Prod.fst h).trans hx
  cases h'

theorem escape_overwrite {t : Nat} (row : Fin t → StretchWord t) (i : Fin t) :
    escape row ≠ row i := by
  intro h
  have h' := congrFun (congrArg Prod.snd h) i
  change (!((row i).2 i)) = (row i).2 i at h'
  cases hbit : (row i).2 i <;> simp [hbit] at h'

#print axioms overwrite_injective
#print axioms overwrite_preserves_protected
#print axioms overwrite_receipt
#print axioms escape_base
#print axioms escape_overwrite
end ATG.C1218
