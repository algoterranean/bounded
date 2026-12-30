import Std

namespace L2094

def eligible (guard short : Bool) (width bound : Nat) : Bool :=
  guard || short || width ≤ bound

theorem eligible_legal_large (width bound : Nat) :
    eligible false false width bound = true ↔ width ≤ bound := by
  simp [eligible]

theorem ineligible_width (guard short : Bool) (width bound : Nat)
    (h : eligible guard short width bound = false) :
    guard = false ∧ short = false ∧ bound < width := by
  cases guard <;> cases short <;> simp_all [eligible]

-- Entire earlier physical prefix is furnished; only a fresh long last sign
-- is deferred. A known-valid challenge has a feasible YES packet even if
-- the signed solver itself does not physically print that witness.
def packetOK (sat submitted sign : Bool) : Bool :=
  if sign then sat else !submitted

theorem one_feasible (sat submitted : Bool) (h : submitted = true → sat = true) :
    ∃ b : Bool, packetOK sat submitted b = true := by
  cases sat <;> cases submitted <;> simp_all [packetOK]

theorem known_correct (sat submitted : Bool)
    (h : submitted = true → sat = true) : packetOK sat submitted sat = true := by
  cases sat <;> cases submitted <;> simp_all [packetOK]

-- Integer doubled-mass form of
-- P(correct ∩ A) ≥ P(A)/2 − 3η when NP correlations are ≤η.
theorem correct_mass (a b a1 b1 eps : Int)
    (ha1 : 2*a1-a ≤ 2*eps) (hb1 : -(2*eps) ≤ 2*b1-b) :
    a - 6*eps ≤ 2*(a-a1-b+2*b1) := by
  omega

theorem mass_exclusion (eligible cheap freshCorrect eps2 eps3 : Int)
    (hlower : eligible - 6*eps2 ≤ 2*(cheap + freshCorrect))
    (hupper : cheap + freshCorrect ≤ 4*eps3) :
    eligible ≤ 6*eps2 + 8*eps3 := by omega

-- Scale coefficient domination with dyadic rational constants represented
-- by a shared denominator. Rounding errors are charged outside this lemma.
theorem clock_budget (d b K delta cap : Nat)
    (h : K*delta ≤ cap) :
    K*(delta*(d*b)) ≤ cap*(d*b) := by
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (d*b) h

#print axioms eligible_legal_large
#print axioms ineligible_width
#print axioms one_feasible
#print axioms known_correct
#print axioms correct_mass
#print axioms mass_exclusion
#print axioms clock_budget

end L2094
