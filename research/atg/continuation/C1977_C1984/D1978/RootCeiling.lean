import Std
namespace D1978

theorem right_inverse_mismatch {α β : Type} (g : α → β) (h : β → α)
    (y : β) (hm : g (h y) ≠ y) : ¬ (∀ b, g (h b) = b) :=
  fun hall => hm (hall y)

theorem timeout_forced (mismatch allFinished inverse : Prop)
    (h : allFinished → inverse)
    (hm : mismatch → ¬inverse)
    (m : mismatch) : ¬ allFinished :=
  fun a => hm m (h a)

theorem first_false_switch (a b c : Prop) (prev : a)
    (split : a → b ∨ c) (noZero : ¬b) : c := by
  rcases split prev with hb | hc
  · exact False.elim (noZero hb)
  · exact hc

theorem cofinal_not_bounded {α : Type} (f : α → Nat)
    (cofinal : ∀ b, ∃ x, b < f x) : ¬ ∃ b, ∀ x, f x ≤ b := by
  intro ⟨b,h⟩; rcases cofinal b with ⟨x,hx⟩
  exact Nat.not_lt_of_ge (h x) hx

theorem squaring_growth (t : Nat) (h : 2 ≤ t) : 2*t ≤ t*t :=
  Nat.mul_le_mul_right t h

#print axioms right_inverse_mismatch
#print axioms timeout_forced
#print axioms first_false_switch
#print axioms cofinal_not_bounded
#print axioms squaring_growth
end D1978
