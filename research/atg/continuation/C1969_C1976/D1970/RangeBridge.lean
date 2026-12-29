import Std
namespace D1970

theorem expand_two {α : Type} (g : α → α × α)
    (surj : ∀ y, ∃ x, g x = y) :
    ∀ y : (α × α) × (α × α),
      ∃ x, (g (g x).1, g (g x).2) = y := by
  intro y
  rcases y with ⟨a,b⟩
  rcases surj a with ⟨u,hu⟩
  rcases surj b with ⟨v,hv⟩
  rcases surj (u,v) with ⟨x,hx⟩
  exact ⟨x,by simp [hx,hu,hv]⟩

theorem expand_projection {α β γ : Type} (g : α → β) (p : β → γ)
    (sg : ∀ y, ∃ x, g x = y) (sp : ∀ z, ∃ y, p y = z) :
    ∀ z, ∃ x, p (g x) = z := by
  intro z
  rcases sp z with ⟨y,hy⟩
  rcases sg y with ⟨x,hx⟩
  exact ⟨x,by rw [hx,hy]⟩

theorem carrier_avoidance_barrier {α β : Type} (g : α → β)
    (surj : ∀ y, ∃ x, g x = y) (y : β)
    (avoid : ∀ x, g x ≠ y) : False := by
  rcases surj y with ⟨x,hx⟩
  exact avoid x hx

theorem elapsed_record_barrier (elapsed size cap : Nat)
    (physical : elapsed ≤ size) (nocarrier : size < cap) :
    elapsed < cap := Nat.lt_of_le_of_lt physical nocarrier

#print axioms expand_two
#print axioms expand_projection
#print axioms carrier_avoidance_barrier
#print axioms elapsed_record_barrier
end D1970
