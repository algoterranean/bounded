import PaperIIExactNegative2442
import PaperIIConventionalFullEquivalence1069

/-! Exact standard equivalence in both directions, for the very same
historical D_bin (not a different standard-equivalent formula). -/
namespace ATG.PaperII.ExactStandard2442
open ATG.BinaryPVFOL ATG.BinaryPVConcreteBridge ATG.BinaryPVLiteralGrammar
open ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.ConventionalNative1068 ATG.PaperII.ConventionalFullEquivalence1069
open PaperI.OrdinaryVerifier PaperI.StandardClocked PaperI.HardNative PNP.Complexity
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem exact_standard_iff :
    Holds standardStructure Fin.elim0 BinaryTDec↔PeqNP := by
  unfold BinaryTDec closed
  exact (compile_exact standardBridge _ _ _ _).trans
    ((standard_ordinary_TDec_native _ _).trans
      (native_polySAT_equiv_clockSAT.symm.trans
        (native_clocked_equiv_poly.symm.trans conventional_PeqNP_iff_native.symm)))

#print axioms exact_standard_iff
end
end ATG.PaperII.ExactStandard2442
