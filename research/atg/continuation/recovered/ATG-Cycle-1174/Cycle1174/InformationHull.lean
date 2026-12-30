import Std
set_option autoImplicit false
namespace Cycle1174

theorem cover_requires_length (k : Nat) (xs : List Nat)
    (h : ∀ a, a < k → a ∈ xs) : k ≤ xs.length := by
  induction k generalizing xs with
  | zero => omega
  | succ k ih =>
    have hk : k ∈ xs := h k (by omega)
    have hr : ∀ a, a < k → a ∈ xs.erase k := by
      intro a ha
      exact (List.mem_erase_of_ne (by omega)).mpr (h a (by omega))
    have hl := ih (xs.erase k) hr
    rw [List.length_erase_of_mem hk] at hl
    have hx : 0 < xs.length := List.length_pos_of_mem hk
    omega

theorem missing (k : Nat) (xs : List Nat) (h : xs.length < k) :
    ∃ a, a < k ∧ a ∉ xs := by
  classical
  by_cases he : ∃ a, a < k ∧ a ∉ xs
  · exact he
  · exact False.elim (Nat.not_le_of_gt h (cover_requires_length k xs (fun a ha => by
      by_cases hm : a ∈ xs
      · exact hm
      · exact False.elim (he ⟨a,ha,hm⟩))))

theorem program_budget_has_hole (r : Nat) (xs : List Nat)
    (h : xs.length ≤ 2^(r+1)) :
    ∃ a, a < 2^(2*r+2) ∧ a ∉ xs := by
  apply missing
  have hp : 2^(r+1) < 2^(2*r+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.lt_of_le_of_lt h hp

-- One excluded point per low-budget program. Membership in the exclusion
-- set suffices to rule out a candidate assignment.
theorem valid_not_printed (xs : List Nat) (print : Nat → Nat) (ok : Nat → Prop)
    (listed : ∀ p, ok p → print p ∈ xs)
    (a : Nat) (valid : a ∉ xs) :
    ∀ p, ok p → print p ≠ a := by
  intro p hp he
  exact valid (he ▸ listed p hp)

-- Robust anchor safety under arbitrary advice drawn from a budgeted family.
theorem anchor_safe (Valid : Nat → Prop) (cost : Nat → Nat)
    (B : Nat) (hard : ∀ x, cost x ≤ B → ¬ Valid x)
    (decoded : Nat) (bound : cost decoded ≤ B) : ¬ Valid decoded :=
  hard decoded bound

theorem budget_compose (a b c C : Nat) (h1 : a ≤ C) (h2 : b ≤ C)
    (h3 : c ≤ C) : a+b+c ≤ 3*C := by omega

#print axioms cover_requires_length
#print axioms missing
#print axioms program_budget_has_hole
#print axioms valid_not_printed
#print axioms anchor_safe
#print axioms budget_compose
end Cycle1174
