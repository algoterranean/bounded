import Std

theorem palette_copy_bound (costs : List Nat) (B : Nat)
    (h : ∀ x ∈ costs, x ≤ B) : costs.sum ≤ B * costs.length := by
  induction costs with
  | nil => simp
  | cons a l ih =>
    have ha : a ≤ B := h a (by simp)
    have hl : ∀ x ∈ l, x ≤ B := fun x hx => h x (by simp [hx])
    have hs := ih hl
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem transformed_length (costs : List Nat) (B L : Nat)
    (h : ∀ x ∈ costs, x ≤ B) (hc : costs.length ≤ L) :
    L + costs.sum ≤ (B + 1) * L := by
  have hh := palette_copy_bound costs B h
  have hi := Nat.mul_le_mul_left B hc
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem polynomial_composition (n a b : Nat) :
    ((n+1)^a)^b = (n+1)^(a*b) := by
  rw [Nat.pow_mul]

#print axioms palette_copy_bound
#print axioms transformed_length
#print axioms polynomial_composition
