import Std
namespace Z1761
theorem hidden_grade_descent (rank : Nat → Nat) (h : ∀ i, 2*rank (i+1) ≤ rank i)
    (k : Nat) (hk : 0 < rank k) : 2^k ≤ rank 0 := by
  have hm : ∀ j, 2^j*rank j ≤ rank 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (h j)) ih
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (2^k) (show 1 ≤ rank k by omega)) (hm k)

theorem cap_conflict {L : Type} (grade : L → Nat) (valid : L → Prop)
    (B : Nat) (bound : ∀ l, valid l → grade l ≤ B)
    (l : L) (hl : valid l) (above : B < grade l) : False :=
  (Nat.not_lt_of_ge (bound l hl)) above

theorem same_grade_no_lower (r : Nat) (hr : 0 < r) : ¬2*r ≤ r := by omega

theorem escaped_ceiling (n k : Nat) (hn : 2 ≤ n) (b : Nat)
    (hb : b < 2^(n^k)) : b < 2^(n^(k+1)) := by
  have hp : 0 < n^k := Nat.pow_pos (by omega)
  have h : n^k ≤ n^(k+1) := by
    rw [Nat.pow_succ]
    have hh := Nat.mul_le_mul_left (n^k) (show 1 ≤ n by omega)
    simpa using hh
  exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) h)

theorem same_label_comparison {F Label : Type} (rank : Label → Nat)
    (valid : F → Label → Prop) (f g : F) (l : Label) (r : Nat)
    (vf : valid f l) (vg : valid g l) :
    (valid f l ∧ 2 * rank l ≤ r) ↔ (valid g l ∧ 2 * rank l ≤ r) := by
  simp [vf,vg]

#print axioms hidden_grade_descent
#print axioms cap_conflict
#print axioms same_grade_no_lower
#print axioms escaped_ceiling
#print axioms same_label_comparison
end Z1761
