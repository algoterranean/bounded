import V0Syntax
import CanonicalStrings

/-! Actual canonical polynomial cut satisfies the literal V0 axiom set of
the new two-sorted proof calculus. Neither the model nor soundness is an
unproved interface: both are imported checked constructions. This result
is for the specified old-language V0 calculus, not TV0/PV1, and does not
yet establish any manuscript-specific countermodel omission. -/
namespace ATG.CanonicalStrings
open ATG.TwoSorted

theorem exact_basic_schema :
    V0.basic = Basic.allAxioms := rfl

theorem canonicalCut_satisfies_V0 : FullFormula.Satisfies canonicalCut V0.Axiom := by
  apply V0.satisfies_base
  · rw [exact_basic_schema]
    exact canonicalCut_V0_semantic.1
  · exact canonicalCut_V0_semantic.2

theorem canonicalCut_V0_sound (p : FullFormula) (h : FullFormula.Provable V0.Axiom p)
    (n : NEnv canonicalCut) (s : SEnv canonicalCut) :
    FullFormula.Holds canonicalCut n s p :=
  FullFormula.theorem_sound h canonicalCut canonicalCut_satisfies_V0 n s

theorem canonicalCut_V0_nonproof (p : FullFormula) (n : NEnv canonicalCut)
    (s : SEnv canonicalCut) (hn : ¬ FullFormula.Holds canonicalCut n s p) :
    ¬ FullFormula.Provable V0.Axiom p :=
  FullFormula.countermodel_nonproof canonicalCut canonicalCut_satisfies_V0 n s hn

#print axioms exact_basic_schema
#print axioms canonicalCut_satisfies_V0
#print axioms canonicalCut_V0_sound
#print axioms canonicalCut_V0_nonproof
end ATG.CanonicalStrings
