import GuardedPowerAxiomEnumeration
import GuardedEffectivePresentation

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- Exact c.e. alternate syntactic presentation of the actual full
prime-power Pareto theory iff its real parameter is computable.
No effective-completeness or semantics-transfer premise. -/
theorem actualPareto_effective_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x : ParetoParameter) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=closedMixedPareto p q x) ↔
      ComputableParetoReal x.val := by
  constructor
  · rintro ⟨T,he,hEq⟩
    exact mixedPareto_effective_consequences_computable p q hpq x (hEq ▸ actual_syntactic_enum T he)
  · intro h
    obtain ⟨h₁,h₂⟩:=computable_complementary_cuts h
    exact ⟨closedTwoPrime p q (1-x.val) x.val 0,closedTwoPrime_godelEnumerable p q h₁ h₂,rfl⟩

#print axioms actualPareto_effective_iff
end
end ATG.GuardedResourcePrograms
