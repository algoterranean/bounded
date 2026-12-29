import AdviceSameSolver
import PaperIIExactStandard2442

/-! Exact conditional native assembly. Only the actual BRCP→physical
controller data and formed checker→Cook interface remain to derive;
this is not headline I3 under BRCP alone. -/
namespace ATG.AdviceNative2431
open ATG.SevenNativeTheory2423 ATG.BinaryPVLiteralGrammar
open ATG.PaperII.ExactSourceTransfer2434 ATG.PaperII.ExactNegative2442
open PNP.Complexity PaperI.OrdinaryVerifier

theorem I3_physical_and_cook (U : Ultrafilter Nat) (D : NativeSolverData U)
    (C : G2436.FixedCook (G2428.fullG U) (sameSolver U D)) (hne : PneqNP) :
    ¬ProvableWith S2PlusExtra BinaryTDec ∧
      ¬ProvableWith S2PlusExtra (.not BinaryTDec) :=
  ⟨actual_nonproof_pos s2Plus_standard (standard_Dbin_false hne),U2_literal_same_solver U D C⟩

theorem S2_standard_ordinary_iff :
    ATG.BinaryPVFOL.Holds ATG.BinaryPVFOL.standardStructure Fin.elim0 BinaryTDec ↔ PeqNP :=
  ATG.PaperII.ExactStandard2442.exact_standard_iff

#print axioms I3_physical_and_cook
#print axioms S2_standard_ordinary_iff
end ATG.AdviceNative2431
