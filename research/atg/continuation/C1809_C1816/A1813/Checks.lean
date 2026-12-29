import Std
namespace A1813
theorem refinement_preserves {K H : Type}
    (Allowed Refined : K → Prop) (Eqn : K → H → Prop)
    (hsub : ∀ k, Refined k → Allowed k)
    (feasible : ∀ k, Allowed k → ∃ h, Eqn k h) :
    ∀ k, Refined k → ∃ h, Eqn k h := by
  intro k hk
  exact feasible k (hsub k hk)

theorem const_contribution {I : Type} (P : I → Prop) (R : I → Bool)
    (v : Bool) (h : ∀ i, P i → R i = v) :
    ∀ i j, P i → P j → R i = R j := by
  intro i j hi hj
  rw [h i hi,h j hj]

theorem slot_fix_preserves {K H : Type}
    (Allowed : K → Prop) (Eqn : K → H → Prop)
    (feasible : ∀ k, Allowed k → ∃ h, Eqn k h)
    (chosen : K) (h : Allowed chosen) : ∃ x, Eqn chosen x := feasible chosen h

theorem capacity (d r i : Nat) (h : i<d) :
    (i+1)*(r+1) ≤ d*(r+1) := by
  exact Nat.mul_le_mul_right (r+1) (Nat.succ_le_of_lt h)

theorem spare_slot (d r i used : Nat) (h : i<d)
    (hu : used≤i*(r+1)+r) : used<d*(r+1) := by
  have h₁ := Nat.mul_le_mul_right (r+1) (Nat.succ_le_of_lt h)
  have he : (i+1)*(r+1)=i*(r+1)+(r+1) := Nat.add_mul i 1 (r+1) |>.trans (by simp)
  calc
    used ≤ i*(r+1)+r := hu
    _ < i*(r+1)+(r+1) := Nat.add_lt_add_left (Nat.lt_succ_self r) _
    _ = (i+1)*(r+1) := he.symm
    _ ≤ d*(r+1) := h₁

end A1813
