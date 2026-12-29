import Std
namespace A1941
theorem paddingNegative {α β : Type} (sat : α → Prop) (pad : β → Prop)
    (lift : α → β) (hlift : ∀ w, sat w → pad (lift w)) (safe : ∀ z, ¬ pad z) :
    ∀ w, ¬ sat w := fun w hw => safe (lift w) (hlift w hw)
theorem paddingCap (history width paid K : Nat) (h : history ≤ width^K) (hw : width ≤ paid) :
    history ≤ paid^K :=
  Nat.le_trans h (Nat.pow_le_pow_left hw K)
theorem shortUnissued (width bound oldGuard : Nat) (h₁ : width ≤ bound)
    (h₂ : bound < oldGuard) : ¬ oldGuard ≤ width := by omega
theorem reificationDebt {α β : Type} (record : α → Prop) (reified : β → Prop)
    (lift : α → β) (h : ∀ x, record x → reified (lift x))
    (safe : ∀ y, ¬ reified y) : ∀ x, ¬ record x :=
  fun x hx => safe (lift x) (h x hx)
theorem localNotEarlier : ∃ current earlier width : Nat,
    current ≤ width ∧ ¬ earlier ≤ width := ⟨1,3,2,by decide,by decide⟩
#print axioms paddingNegative
#print axioms paddingCap
#print axioms shortUnissued
#print axioms reificationDebt
end A1941
