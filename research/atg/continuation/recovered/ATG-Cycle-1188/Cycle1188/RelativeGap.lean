import Std
set_option autoImplicit false
namespace Cycle1188

def internal (B : Nat → Nat) (cost : Nat) : Prop := ∃ j, cost ≤ B j

theorem gap_correct (B : Nat → Nat) (j m : Nat)
    (gap : ∀ k, m ≤ B k → m ≤ B (j+1)) :
    internal B m ↔ m ≤ B (j+1) := by
  constructor
  · rintro ⟨k,hk⟩
    exact gap k hk
  · intro h
    exact ⟨j+1,h⟩

theorem double_iter (B : Nat → Nat)
    (grow : ∀ j, 2*B j ≤ B (j+1)) (j r : Nat) :
    2^r*B j ≤ B (j+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ]
    calc
      2^r*2*B j = 2*(2^r*B j) := by ac_rfl
      _ ≤ 2*B (j+r) := Nat.mul_le_mul_left 2 ih
      _ ≤ B (j+(r+1)) := grow (j+r)

theorem absorb_linear (B : Nat → Nat)
    (grow : ∀ j, 2*B j ≤ B (j+1)) (j r C b m n : Nat)
    (hc : 2*C ≤ 2^r) (hb : b ≤ B j) (hn : n ≤ B j)
    (hm : m ≤ C*n+C*b) :
    m ≤ B (j+r) := by
  have hh : C*n ≤ C*B j := Nat.mul_le_mul_left _ hn
  have hh' : C*b ≤ C*B j := Nat.mul_le_mul_left _ hb
  calc
    m ≤ C*n+C*b := hm
    _ ≤ C*B j+C*B j := Nat.add_le_add hh hh'
    _ = (2*C)*B j := by rw [Nat.mul_assoc]; omega
    _ ≤ 2^r*B j := Nat.mul_le_mul_right _ hc
    _ ≤ B (j+r) := double_iter B grow j r

-- An internal (union-of-stages) cut cannot have an accepted largest index.
theorem no_largest (B : Nat → Nat) (P : Nat → Prop)
    (grow : ∀ j, 2*B j ≤ B (j+1))
    (positive : ∀ j, 0 < B j)
    (every_stage : ∀ j, P (B j))
    (only_internal : ∀ x, P x → internal B x)
    (m : Nat) (hPm : P m) (largest : ∀ x, P x → x ≤ m) : False := by
  obtain ⟨j,hj⟩ := only_internal m hPm
  have hmax := largest (B (j+1)) (every_stage (j+1))
  have h := grow j
  have hp := positive j
  omega

-- If an actual accepting/rejecting predicate has an adjacent boundary,
-- a witness-cost jump bounded by the cut is impossible there.
theorem adjacent_conflict (B : Nat → Nat) (m0 m1 : Nat)
    (pos : internal B m0) (neg : ¬ internal B m1)
    (smooth : ∀ j, m0 ≤ B j → ∃ k, m1 ≤ B k) : False := by
  obtain ⟨j,hj⟩ := pos
  exact neg (smooth j hj)

-- Dyadic points obey the counting envelope: counting by itself cannot
-- force an empty interval between adjacent multiplicative scales.
theorem dyadic_tail_budget (r : Nat) : r+1 ≤ 2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ]
    have hh := Nat.mul_le_mul_right 2 ih
    omega

#print axioms gap_correct
#print axioms double_iter
#print axioms absorb_linear
#print axioms no_largest
#print axioms adjacent_conflict
#print axioms dyadic_tail_budget
end Cycle1188
