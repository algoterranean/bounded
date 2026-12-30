import Std
namespace G1876

/-- An observed record is replaceable only for a check that actually factors
through all fields read from that occurrence. -/
theorem observed_check {R O : Type} (obs : R → O) (check : O → Bool)
    (r s : R) (h : obs r = obs s) : check (obs r) = check (obs s) := by rw [h]

theorem joint_check {R O : Type} (obs : R → O) (check : O → O → Bool)
    (a b c d : R) (ha : obs a = obs c) (hb : obs b = obs d) :
    check (obs a) (obs b) = check (obs c) (obs d) := by rw [ha,hb]

/-- If observation-equivalent children are no larger, a real parent with
additive packed sizes remains below its original written size. -/
theorem cap_two (over a b a' b' C : Nat)
    (h₁ : a' ≤ a) (h₂ : b' ≤ b) (hc : over+a+b ≤ C) :
    over+a'+b' ≤ C := by omega

/-- Saturating at C+1 preserves exact feasibility, including the boundary C. -/
theorem sat_cost_eq (C a b : Nat) :
    min (C+1) (min (C+1) a + min (C+1) b) = min (C+1) (a+b) := by omega

theorem sat_feasible (C a : Nat) : min (C+1) a ≤ C ↔ a ≤ C := by omega

/-- One chosen physical child per occurrence still pays both copies even
when the two records are equal. -/
def nestedSize (leaf localOver : Nat) : Nat → Nat
  | 0 => leaf
  | n+1 => localOver + nestedSize leaf localOver n + nestedSize leaf localOver n

theorem duplicated_physical_lower (leaf localOver d : Nat) :
    2^d * leaf ≤ nestedSize leaf localOver d := by
  induction d with
  | zero => simp [nestedSize]
  | succ k ih =>
    simp only [Nat.pow_succ,nestedSize]
    rw [Nat.mul_comm (2^k) 2, Nat.mul_assoc, Nat.two_mul]
    omega

/-- Separate projection fibers do not imply one joint fiber for an aliased
physical witness: actual records can be exactly the diagonal. -/
theorem alias_obstruction :
    (∃ x y : Bool, x = y ∧ x = false) ∧
    (∃ x y : Bool, x = y ∧ y = true) ∧
    ¬ (∃ x y : Bool, x = y ∧ x = false ∧ y = true) := by
  decide

#print axioms observed_check
#print axioms joint_check
#print axioms cap_two
#print axioms sat_cost_eq
#print axioms sat_feasible
#print axioms duplicated_physical_lower
#print axioms alias_obstruction
end G1876
