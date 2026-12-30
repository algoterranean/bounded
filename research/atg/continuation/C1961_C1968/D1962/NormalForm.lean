import Std
namespace D1962

theorem transport_compose {α β γ : Type} (P : α → Prop) (Q : β → Prop) (R : γ → Prop)
    (f : α → β) (g : β → γ) (u : β → α) (v : γ → β)
    (hf : ∀ x, P x → Q (f x)) (hg : ∀ y, Q y → R (g y))
    (hu : ∀ y, Q y → P (u y)) (hv : ∀ z, R z → Q (v z)) :
    (∀ x, P x → R (g (f x))) ∧ (∀ z, R z → P (u (v z))) := by
  exact ⟨fun x hx => hg _ (hf _ hx),fun z hz => hu _ (hv _ hz)⟩

theorem pure_removal (A B : Prop) (h : A) : (A ∨ B) := Or.inl h

theorem resolution_iff (A B : Prop) :
    (∃ x : Bool, ((x = true) ∨ A) ∧ ((x = false) ∨ B)) ↔ A ∨ B := by
  constructor
  · intro ⟨x,h₁,h₂⟩
    cases x
    · rcases h₁ with h | h
      · contradiction
      · exact Or.inl h
    · rcases h₂ with h | h
      · contradiction
      · exact Or.inr h
  · intro h
    rcases h with h | h
    · exact ⟨false,Or.inr h,Or.inl rfl⟩
    · exact ⟨true,Or.inl rfl,Or.inr h⟩

theorem cycle_propagate (f : Nat → Bool) (n : Nat)
    (step : ∀ i, i < n → f i = true → f (i+1) = true)
    (h : f 0 = true) : ∀ i, i ≤ n → f i = true := by
  intro i
  induction i with
  | zero => intro _; exact h
  | succ i ih =>
    intro hi
    exact step i (Nat.lt_of_succ_le hi) (ih (Nat.le_of_succ_le hi))

theorem source_normal_form_pullback (r : Nat) (old new : Fin r → Prop)
    (replay : (∀ i, new i) → ∀ i, old i)
    (wins : ∃ i, ¬ old i) : ¬ (∀ i, new i) := by
  intro h
  rcases wins with ⟨i,hi⟩
  exact hi (replay h i)

#print axioms transport_compose
#print axioms pure_removal
#print axioms resolution_iff
#print axioms cycle_propagate
#print axioms source_normal_form_pullback
end D1962
