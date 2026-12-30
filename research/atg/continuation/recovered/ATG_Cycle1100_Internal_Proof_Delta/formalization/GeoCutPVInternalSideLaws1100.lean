import GeoCutPVLiteralBounds1100

/-! All five genuine arithmetic side conditions have literal proof
    objects in the repository's named binary-PV deduction calculus.
    No axiom expressing standard correctness of the geometric verifier
    is included in these proofs. -/
namespace ATG.GeoCutPVInternalSideLaws1100
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVInternalCaps1100
open ATG.GeoCutPVLiteralCaps1100
noncomputable section

def internalSideLaws : Form 3:=.and seedLaw (.and costLaw
    (.and (.all (.le (candidateTerm Ntight) (weaken candidateBound)))
      (.and (.all (.le (candidateTerm Lcap) (weaken candidateBound))) reorderLaw)))
def closedSideLaws : Form 0:=close3 internalSideLaws

theorem internalSideLaws_derived : Derives [] internalSideLaws:=by
  exact .andI seed_derived (.andI costLaw_derived (.andI (.allI tightBoundD) (.andI (.allI liftBoundD) reorder_derived)))

theorem closedSideLaws_derived : Derives [] closedSideLaws:=by
  exact .allI (.allI (.allI internalSideLaws_derived))

theorem closedSideLaws_models (M:Structure)(h:AxModel M):Holds M Fin.elim0 closedSideLaws:=
  sound M h closedSideLaws_derived Fin.elim0 (by simp [validContext])

#print axioms internalSideLaws_derived
#print axioms closedSideLaws_derived
end
end ATG.GeoCutPVInternalSideLaws1100
