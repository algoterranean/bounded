import Std
namespace A1981
theorem resolveForward (a b p : Bool)
    (h₁ : a || p = true) (h₂ : b || !p = true) : a || b = true := by
  cases a <;> cases b <;> cases p <;> simp_all
theorem residualForward {α : Type} (raw residual : α → Prop)
    (nodes : List (α → Prop))
    (derive : ∀ x, raw x → ∀ n, n ∈ nodes → n x)
    (read : ∀ x, (∀ n, n ∈ nodes → n x) → residual x) :
    ∀ x, raw x → residual x := fun x hx => read x (derive x hx)
theorem widthPairBound (pos neg bound : Nat) (hp : pos ≤ bound) (hn : neg ≤ bound) :
    pos * neg ≤ bound * bound := Nat.mul_le_mul hp hn
theorem sealedCoreSafe {α β : Type} (raw : α → Prop) (sealed : β → Prop)
    (lift : α → β) (project : ∀ x, raw x → sealed (lift x))
    (omission : ∀ y, ¬ sealed y) : ∀ x, ¬ raw x :=
  fun x hx => omission (lift x) (project x hx)
theorem capComposed (work size paid k : Nat) (h : work ≤ size^k) (hp : size ≤ paid) :
    work ≤ paid^k := Nat.le_trans h (Nat.pow_le_pow_left hp k)
#print axioms resolveForward
#print axioms residualForward
#print axioms widthPairBound
#print axioms sealedCoreSafe
end A1981
