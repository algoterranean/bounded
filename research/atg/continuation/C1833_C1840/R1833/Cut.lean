import Std

-- Local GF(2) coefficient isolation: all off-diagonal contributions vanish.
def xorSum (xs : List Bool) : Bool := xs.foldl Bool.xor false

theorem xor_fold_zero (xs : List Bool) (b : Bool)
    (h : ∀ x ∈ xs, x = false) : xs.foldl Bool.xor b = b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = false := h x (by simp)
    have ht : ∀ y ∈ xs, y = false := by
      intro y hy
      exact h y (by simp [hy])
    simp only [List.foldl_cons, hx, Bool.xor_false]
    exact ih b ht

theorem diagonal_coefficient_zero (others : List Bool) (c : Bool)
    (h : ∀ x ∈ others, x = false)
    (hz : others.foldl Bool.xor c = false) : c = false := by
  rw [xor_fold_zero others c h] at hz
  exact hz

theorem nonzero_diagonal_separates_rows {α β : Type}
    (pair : α → β → Bool) (u v : α) (w : β)
    (hd : pair u w = true) (ho : pair v w = false) : u ≠ v := by
  intro he
  rw [he] at hd
  rw [ho] at hd
  contradiction

#print axioms xor_fold_zero
#print axioms diagonal_coefficient_zero
#print axioms nonzero_diagonal_separates_rows
