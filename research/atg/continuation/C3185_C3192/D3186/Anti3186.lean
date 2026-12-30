import Std
namespace ATG.Anti3186

-- The extra gate y*one and final zero constraint preserve original
-- clause-falsifier-zero relation in every valid binary assignment.
theorem real_gate (y z one : Bool) (ho:one=true)
    (h:z=(y && one)) : z=false ↔ y=false := by
  subst one
  simpa using h

-- Simultaneously violate auxiliary gate and direct final const constraint
-- when the anti-assignment's shared one variable equals zero.
theorem anti_gate (y : Bool) :
    true ≠ (y && false) ∧ true ≠ false := by
  cases y <;> decide

theorem anti_link (x : Bool) : x≠(!x) := by
  cases x <;> decide

-- Actual ST local Schur residuals for the four displayed 3×3 blocks.
theorem add_bad_residual (w u v : Bool)(h:w≠Bool.xor u v) :
    Bool.xor w (Bool.xor u v)=true := by
  cases w <;> cases u <;> cases v <;> simp_all

theorem mul_bad_residual (w u v : Bool)(h:w≠(u&&v)) :
    Bool.xor w (u&&v)=true := by
  cases w <;> cases u <;> cases v <;> simp_all

theorem eq_bad_residual (w u : Bool)(h:w≠u) :
    Bool.xor w u=true := by
  cases w <;> cases u <;> simp_all

-- A rectangle occurrence and its off-block auxiliary cancel at
-- one off-diagonal entry; actual diagonal entry remains unchanged.
theorem cancel_offblock (x : Bool) : Bool.xor x x=false := by
  cases x <;> decide

#print axioms real_gate
#print axioms anti_gate
#print axioms anti_link
#print axioms add_bad_residual
#print axioms mul_bad_residual
#print axioms eq_bad_residual
#print axioms cancel_offblock
end ATG.Anti3186
