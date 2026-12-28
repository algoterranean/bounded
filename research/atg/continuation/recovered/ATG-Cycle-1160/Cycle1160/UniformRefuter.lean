import Std

set_option autoImplicit false

namespace Cycle1160

variable {Code Formula Witness : Type}

def Success (legit : Formula → Witness → Prop)
    (runs : Code → Formula → Witness → Nat → Prop)
    (e : Code) (F : Formula) (clock : Nat) : Prop :=
  ∃ w t, legit F w ∧ runs e F w t ∧ t ≤ clock

def WitnessedFailure (legit : Formula → Witness → Prop)
    (runs : Code → Formula → Witness → Nat → Prop)
    (base : Formula → Nat) (s : Nat) (e : Code) (z : Formula × Witness) : Prop :=
  legit z.1 z.2 ∧ ¬ Success legit runs e z.1 (base z.1 ^ s)

theorem clock_floor (b s : Nat) (hb : 2 ≤ b) : 2^s ≤ b^s :=
  Nat.pow_le_pow_left hb s

-- The self-describing compiler is a mathematical interface, not a checked
-- native universal interpreter. This verifies the downstream diagonal step.
theorem no_fast_self_refuter
    (legit : Formula → Witness → Prop)
    (runs : Code → Formula → Witness → Nat → Prop)
    (base : Formula → Nat) (s : Nat) (e : Code)
    (f : Code → Formula × Witness) (cost : Nat)
    (hb : 2 ≤ base (f e).1)
    (hcompile : runs e (f e).1 (f e).2 cost)
    (hfast : cost ≤ 2^s) :
    ¬ WitnessedFailure legit runs base s e (f e) := by
  intro hf
  apply hf.2
  exact ⟨(f e).2, cost, hf.1, hcompile,
    Nat.le_trans hfast (clock_floor _ _ hb)⟩

theorem refuter_requires_large_self_cost
    (legit : Formula → Witness → Prop)
    (runs : Code → Formula → Witness → Nat → Prop)
    (base : Formula → Nat) (s : Nat) (e : Code)
    (f : Code → Formula × Witness) (cost : Nat)
    (hb : 2 ≤ base (f e).1)
    (hcompile : runs e (f e).1 (f e).2 cost)
    (hf : WitnessedFailure legit runs base s e (f e)) :
    2^s < cost := by
  apply Nat.lt_of_not_ge
  intro h
  exact no_fast_self_refuter legit runs base s e f cost hb hcompile h hf

theorem time_description_budget
    (cost C size k c b s : Nat)
    (hcost : cost ≤ C * size^k)
    (hC : C ≤ 2^c) (hsize : size ≤ 2^b)
    (hbudget : c+b*k ≤ s) : cost ≤ 2^s := by
  have h1 : size^k ≤ (2^b)^k := Nat.pow_le_pow_left hsize k
  have h2 : cost ≤ 2^c * (2^b)^k :=
    Nat.le_trans hcost (Nat.mul_le_mul hC h1)
  rw [← Nat.pow_mul, ← Nat.pow_add] at h2
  exact Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) hbudget)

theorem uniform_advice_budget_obstruction
    (legit : Formula → Witness → Prop)
    (runs : Code → Formula → Witness → Nat → Prop)
    (base : Formula → Nat) (s : Nat) (e : Code)
    (f : Code → Formula × Witness) (cost C size k c b : Nat)
    (hb : 2 ≤ base (f e).1)
    (hcompile : runs e (f e).1 (f e).2 cost)
    (hf : WitnessedFailure legit runs base s e (f e))
    (hcost : cost ≤ C * size^k)
    (hC : C ≤ 2^c) (hsize : size ≤ 2^b) :
    s < c+b*k := by
  apply Nat.lt_of_not_ge
  intro h
  have budget := time_description_budget cost C size k c b s hcost hC hsize h
  exact no_fast_self_refuter legit runs base s e f cost hb hcompile budget hf

-- Tiny pair of inconsistent requirements ensures a real counterexample even
-- for the diagonal constant-output solver. This is separate from trace size.
theorem constant_output_has_failure (a : Bool) : ∃ F : Bool, a ≠ F := by
  cases a
  · exact ⟨true, by decide⟩
  · exact ⟨false, by decide⟩

#print axioms clock_floor
#print axioms no_fast_self_refuter
#print axioms refuter_requires_large_self_cost
#print axioms time_description_budget
#print axioms uniform_advice_budget_obstruction
#print axioms constant_output_has_failure
end Cycle1160
