import Signed3006
import PaperIIBinarySharpSAT1071
import PaperIIBinaryBridge1071
namespace A3006
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.TypedNativeTotal
open ATG.PaperII.SourceMarkerClosure ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.SourceV0Comprehension1070
open ATG.PaperII.BinarySharpSAT1071 ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.BinaryPVLiteralGrammar ATG.BinaryPVFOL ATG.TwoSorted
open PaperI.OrdinaryVerifier
noncomputable section
set_option maxHeartbeats 1000000

theorem binary_signed_iff (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g)(P:Structure)
    (B:Bridge P (oldModel U g cl)):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec↔SignedTotal U g:=by
  unfold BinaryTDec closed
  rw [compile_exact B]
  exact (OrdinaryTDecFormula_sem _ (old_satisfies_V0 U g cl) _ _).trans
    ((A2998.old_typed_iff U g cl hg).trans (signed_typed_iff U g).symm)

theorem actual_binary_signed_iff (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g)(C:BClosed U g):
    ATG.BinaryPVFOL.Holds (BinaryStructure1071.model U g C) Fin.elim0 BinaryTDec↔SignedTotal U g:=
  binary_signed_iff U g cl hg _ (ATG.PaperII.BinaryBridge1071.bridge U g cl C)

#print axioms binary_signed_iff
#print axioms actual_binary_signed_iff
end
end A3006
