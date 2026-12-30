import ActualStrictT2Assembly2446
import IOUSActualModel2445
import PaperIIExactPCM2442

/-! The ordinary complexity premises (NP=coNP, and P≠NP for I4)
are the only remaining complexity premises. The explicit strict Cook
compiler premise asserts finite standard code compilation and represented
witness decoding, not arithmetic-model totality or theorem truth. -/
namespace ATG.PaperII.NativeT2Assembly2446
open ATG.C2430 ATG.SevenNativeTheory2423
open ATG.PaperII.FullBoundedTransfer2446 ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.IOUSNative2421 ATG.PaperII.ExactPCM2442
open ATG.PaperII.OrdinaryOldTotal1070 ATG.PaperII.SourceOldBinding1069
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker
open PaperI.OrdinaryVerifier PNP.Complexity
noncomputable section
set_option maxHeartbeats 1500000

def GeneralStrictCompiler : Prop :=
  ∀ (U:Large Bits)(g:Nat→Routine),Covers g→SourceStrictCompiler U g

/-- Same actual IO-US source model with ambient SAT agreement and the
    original historical closed binary deterministic SAT sentence. -/
theorem U3_ious_compiled (io:IOUS V FP H)(cook:GeneralStrictCompiler)
    (h:ConventionalNPCoNP):
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) := by
  obtain ⟨P,cl,hg,ht,_,hAmbient⟩:=actual_ious_model_ambient io
  apply U3_ordinary_compiled_source P.U P.g cl hAmbient (cook P.U P.g hg) h
  intro n s
  exact typed_to_literal P.U P.g cl hg (actual_terminal_transfer P.U P.g cl hg) ht n s

theorem I4_ious_compiled (io:IOUS V FP H)(cook:GeneralStrictCompiler)
    (h:ConventionalNPCoNP)(hne:PneqNP):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) := by
  obtain ⟨P,cl,hg,ht,_,hAmbient⟩:=actual_ious_model_ambient io
  apply I4_ordinary_compiled_source P.U P.g cl hAmbient (cook P.U P.g hg) h _ hne
  intro n s
  exact typed_to_literal P.U P.g cl hg (actual_terminal_transfer P.U P.g cl hg) ht n s

#print axioms U3_ious_compiled
#print axioms I4_ious_compiled
end
end ATG.PaperII.NativeT2Assembly2446
