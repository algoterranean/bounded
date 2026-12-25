import GuardedProofSearch
import GuardedExactScope
import GuardedCompactEffective
import GuardedFiniteComplete

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- Canonical syntax, exact scope, finite axiom witnesses and all proof rows
have been verified. The sole remaining *recursion-theoretic* interface of
this proof enumeration route is the primitive recursiveness of the explicit
finite numerical rule checker, in particular its binder substitutions. -/
theorem actual_enum_of_numeric_checker
    (hCheck : Primrec (fun x : List Nat × List (List Nat) × Nat =>
      codedProofCheck x.1 x.2.1 x.2.2)) :
    ∀ T : Theory,GodelEnumerable T→GodelEnumerable (syntacticClosed T) :=
  syntactic_enum_of_checker hCheck closedCodeCheck closedCodeCheck_prim closedCodeCheck_exact

#print axioms actual_enum_of_numeric_checker
end
end ATG.GuardedResourcePrograms
