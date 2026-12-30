import Std
namespace A1965

theorem relativeProject {α ι : Type} (raw : α → Prop) (target : ι → α → Prop)
    (checked : ∀ x, raw x → (∀ i, ¬ target i x) → False)
    (x : α) (hx : raw x) : ∃ i, target i x := by
  exact Classical.byContradiction (fun h => checked x hx (fun i hi => h ⟨i,hi⟩))

theorem modeSafety {α ι : Type} (raw : α → Prop) (target : ι → α → Prop)
    (project : ∀ x, raw x → ∃ i, target i x)
    (omission : ∀ i x, ¬ target i x) : ∀ x, ¬ raw x := by
  intro x hx
  obtain ⟨i,hi⟩ := project x hx
  exact omission i x hi

theorem localIdeal {α : Type} (raw : α → Prop) (src mult out : α → Nat)
    (hsrc : ∀ x, raw x → src x = 0)
    (identity : ∀ x, out x = src x * mult x) :
    ∀ x, raw x → out x = 0 := by
  intro x hx
  rw [identity, hsrc x hx, Nat.zero_mul]

theorem dagDescent (a b c : Nat) (h₁ : c < b) (h₂ : b < a) : c < a := Nat.lt_trans h₁ h₂
theorem fixedCap (history size paid k : Nat) (h : history ≤ size^k) (hs : size ≤ paid) :
    history ≤ paid^k := Nat.le_trans h (Nat.pow_le_pow_left hs k)

#print axioms relativeProject
#print axioms modeSafety
#print axioms localIdeal
end A1965
