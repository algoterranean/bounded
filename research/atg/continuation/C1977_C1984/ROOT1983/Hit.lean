import Std
namespace Hit

theorem no_global_right_inverse {X Y : Type} (G : X → Y) (S : Y → X)
    (bad : ∃ y, G (S y) ≠ y) : ¬ ∀ y, G (S y) = y := by
  intro h
  obtain ⟨y,hy⟩ := bad
  exact hy (h y)

theorem first_list_choice {X Y : Type} (G : X → Y) (xs : List X) (y : Y)
    (h : ∃ x ∈ xs, G x = y) : ∃ x, G x = y := by
  obtain ⟨x,_,hx⟩ := h
  exact ⟨x,hx⟩

theorem successful_inverse_injective {X Y : Type} (G : X → Y) (S : Y → X)
    (y z : Y) (hy : G (S y) = y) (hz : G (S z) = z)
    (eq : S y = S z) : y = z := by
  rw [← hy, eq, hz]

theorem timeout_from_failure {X Y : Type} (G : X → Y)
    (S : Y → X) (y : Y) (Timeout : Prop)
    (hasRoot : ∃ x, G x = y)
    (noTimeout : (∃ x, G x = y) → ¬ Timeout → G (S y) = y)
    (bad : G (S y) ≠ y) : ¬ ¬ Timeout := by
  intro hn
  exact bad (noTimeout hasRoot hn)

theorem clipped_cofinal (b T t : Nat)
    (elapsed : min b T < t) (cap : t ≤ T) :
    b < t ∧ b < T := by
  have h : b < T := by
    apply Nat.lt_of_not_ge
    intro ht
    rw [Nat.min_eq_right ht] at elapsed
    exact (Nat.not_lt_of_ge cap) elapsed
  rw [Nat.min_eq_left (Nat.le_of_lt h)] at elapsed
  exact ⟨elapsed,h⟩

#print axioms no_global_right_inverse
#print axioms first_list_choice
#print axioms successful_inverse_injective
#print axioms timeout_from_failure
#print axioms clipped_cofinal
end Hit
