import Std
namespace A1989
theorem contextWeakening (c l d : Bool) (hsub : c = true → d = true) (h : c || l = true) :
    d || l = true := by
  cases c <;> cases l <;> cases d <;> simp_all
theorem liftResolve (ctx a b x : Bool)
    (h₁ : ctx || a || x = true) (h₂ : ctx || b || !x = true) : ctx || a || b = true := by
  cases ctx <;> cases a <;> cases b <;> cases x <;> simp_all
theorem localTransfer (ctx premises goal : Prop) (check : premises → goal)
    (h : ctx ∨ premises) : ctx ∨ goal := h.elim Or.inl (fun p => Or.inr (check p))
theorem contextCarry {α : Type} (raw ctx loc : α → Prop)
    (derive : ∀ w, raw w → ¬ ctx w → loc w) :
    ∀ w, raw w → ctx w ∨ loc w := by
  intro w hw
  classical
  by_cases h : ctx w
  · exact Or.inl h
  · exact Or.inr (derive w hw h)
theorem cap (history extent paid k : Nat) (h : history ≤ extent^k) (he : extent ≤ paid) :
    history ≤ paid^k := Nat.le_trans h (Nat.pow_le_pow_left he k)
#print axioms liftResolve
#print axioms localTransfer
#print axioms cap
end A1989
