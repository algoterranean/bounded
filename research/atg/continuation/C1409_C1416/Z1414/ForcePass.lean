import Init

namespace Z1414
-- yes: physical terminal polarity; valid: actual submitted candidate;
-- supplied: separate YES witness verifies.
def Pass (yes valid supplied : Bool) : Prop :=
  if yes then supplied = true else valid = false

theorem forced_first_pass (valid : Bool) : Pass valid valid valid := by
  cases valid <;> simp [Pass]

theorem forced_yes_lifts (candidate : Bool) : Pass true candidate true := by
  cases candidate <;> simp [Pass]

theorem forced_no_lifts (candidate : Bool) : candidate = false → Pass false candidate false := by
  intro h
  subst candidate
  simp [Pass]

theorem only_upgrade_failure (first candidate : Bool) :
    ¬ Pass first candidate first ↔ first = false ∧ candidate = true := by
  cases first <;> cases candidate <;> simp [Pass]

theorem old_pass_on_upgrade_is_yes (old supplied : Bool) :
    Pass old true supplied → old = true ∧ supplied = true := by
  cases old <;> cases supplied <;> simp [Pass]

#print axioms forced_first_pass
#print axioms forced_yes_lifts
#print axioms forced_no_lifts
#print axioms only_upgrade_failure
#print axioms old_pass_on_upgrade_is_yes
end Z1414
