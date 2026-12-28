import Std
namespace C1158

def iterate (F : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => F (iterate F k x)

theorem iter_mono (F : Nat → Nat) (hf : ∀ x y, x ≤ y → F x ≤ F y)
    (k x y : Nat) (hxy : x ≤ y) : iterate F k x ≤ iterate F k y := by
  induction k with
  | zero => exact hxy
  | succ k ih => exact hf _ _ ih

theorem iter_ge (F : Nat → Nat) (hf : ∀ x, x ≤ F x)
    (k x : Nat) : x ≤ iterate F k x := by
  induction k with
  | zero => exact Nat.le_refl x
  | succ k ih => exact Nat.le_trans ih (hf _)

-- Abstract backward elimination: if a final refutation has size t and each
-- elimination increases the bound by F, the root has a proof at F^r(t).
theorem backward_budget (F : Nat → Nat) (P : Nat → Nat → Prop)
    (step : ∀ i t, P (i+1) t → P i (F t))
    (r t : Nat) (last : P r t) : P 0 (iterate F r t) := by
  induction r generalizing t with
  | zero => exact last
  | succ r ih =>
    have h := ih (F t) (step r t last)
    -- iterate F r (F t) = iterate F (r+1) t
    have comm : ∀ k x, iterate F k (F x) = F (iterate F k x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k hk => intro x; simp [iterate, hk]
    simpa [iterate, comm] using h

theorem fdp_threshold (a b d : Nat) (h : min a b ≤ d) (hb : d < b) : a ≤ d := by
  by_cases hab : a ≤ b
  · simpa [Nat.min_eq_left hab] using h
  · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge hab)
    rw [Nat.min_eq_right hba] at h
    omega

theorem profile_witness (n t : Nat) (P : Nat → Nat → Prop)
    (h : ∃ j, j ≤ n ∧ ∀ b, b ≤ t → ¬ P j b) :
    ¬ (∀ j, j ≤ n → ∃ b, b ≤ t ∧ P j b) := by
  obtain ⟨j,hj,hno⟩ := h
  intro he
  obtain ⟨b,hb,hp⟩ := he j hj
  exact hno b hb hp

#print axioms iter_mono
#print axioms iter_ge
#print axioms backward_budget
#print axioms fdp_threshold
#print axioms profile_witness
end C1158
