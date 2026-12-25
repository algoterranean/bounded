import PaperIIICantorBooleanOracleUpper
import PaperIIICantorBooleanDegree

namespace ATG.GuardedResourcePrograms
open scoped Computability
noncomputable section
/-- Exact manuscript native propositional degree theorem, genuine
Mathlib oracle reducibility in both directions, no H oracle. -/
theorem cantorFiber_propositional_degree (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) : nativeBooleanOracle p q S ≡ᵀ setOracle S :=
  ⟨nativeBoolean_turing_upper p q hpq S,nativeBoolean_turing_lower p q hpq S⟩

#print axioms cantorFiber_propositional_degree
end
end ATG.GuardedResourcePrograms
