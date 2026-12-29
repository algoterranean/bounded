import Std
namespace A1917
theorem coverageBound (covered neg pos e₁ e₂ : Nat)
    (h : covered ≤ neg + pos) (hn : neg ≤ e₁) (hp : pos ≤ e₂) :
    covered ≤ e₁ + e₂ := by omega
theorem coveredCases {α : Type} (covered neg pos : α → Prop)
    (h : ∀ x, covered x → neg x ∨ pos x) (x : α) (hc : covered x) :
    neg x ∨ pos x := h x hc
theorem noCoveredCase {α : Type} (covered neg pos : α → Prop)
    (h : ∀ x, covered x → neg x ∨ pos x)
    (hn : ∀ x, ¬ neg x) (hp : ∀ x, ¬ pos x) : ∀ x, ¬ covered x := by
  intro x hx; rcases h x hx with hx | hx
  · exact hn x hx
  · exact hp x hx
theorem rankDescent (i j k : Nat) (h₁ : k < j) (h₂ : j < i) : k < i := Nat.lt_trans h₁ h₂
theorem promoteSink {α : Type} (old fresh : α → Prop) (x : α) (h : fresh x) : old x ∨ fresh x :=
  Or.inr h
#print axioms coverageBound
#print axioms noCoveredCase
end A1917
