import Lean
namespace Root1543
theorem monotone_iter_step {α : Type} (R : α → α → Prop)
    (f : α → α) (mono : ∀ x y, R x y → R (f x) (f y))
    (x : α) (h : R x (f x)) : R (f x) (f (f x)) := mono x (f x) h
theorem strict_rank_progress {α : Type} (f : α → α) (rank : α → Nat)
    (h : ∀ x, x ≠ f x → rank x < rank (f x))
    (x : α) (cap : Nat) (atCap : rank x = cap) (bounded : rank (f x) ≤ cap) :
    x = f x := by
  by_cases eq : x = f x
  · exact eq
  · have := h x eq
    omega
theorem signed_flip_involutive (x s : Bool) : xor (xor x s) s = x := by
  cases x <;> cases s <;> decide
end Root1543
