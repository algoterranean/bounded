import Std
namespace Scale

theorem ordered_mask {A : Type} (M Good : A → Prop)
    (old : ∀ x, M x → Good x) (new : A → Prop) (sub : ∀ x, new x → M x) :
    ∀ x, new x → Good x := by
  intro x hx
  exact old x (sub x hx)

theorem actual_catalog {W : Type} (valid : W → Prop)
    (xs : List W) (good : ∃ w ∈ xs, valid w) :
    ¬ (∀ w ∈ xs, ¬ valid w) := by
  intro h
  obtain ⟨w,hw,hv⟩ := good
  exact h w hw hv

theorem repeated_key {F : Type} (f g : F) (eq : f = g)
    (Correct : F → Prop) (old : Correct g) : Correct f := by
  rw [eq]
  exact old

theorem budget_chain (a m : Nat) :
    let s := max a m + 3
    let b := s+5
    a ≤ s ∧ m ≤ s ∧ s+3 ≤ b := by
  dsimp
  omega

theorem degree_domination (τ d n : Nat)
    (h : τ ≤ 2^d) : τ ≤ (n+2)^d := by
  exact Nat.le_trans h (Nat.pow_le_pow_left (by omega) d)

#print axioms ordered_mask
#print axioms actual_catalog
#print axioms repeated_key
#print axioms budget_chain
#print axioms degree_domination
end Scale
