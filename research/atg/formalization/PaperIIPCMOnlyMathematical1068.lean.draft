import PaperIIControllerPreCompose1068
import PaperIIConventionalNative1068
import PaperIIControllerTimedSimulator
import PaperIIControllerTwoClockTable
import PaperIIControllerSearchWrapFull1068

/-! Exact literal PCM result, eliminating every implementation premise
by composing the genuine native source-buffer, timed simulator, two-clock
timer/initializer and search-output wrappers. The mathematical PCM and
native SAT lower premise are not proved here. -/
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMOnlyMathematical1068
open PaperI.Native PCMKernelClosure ControllerWordOps ControllerSourceAtFinish
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2
open ControllerPreCompose1068
noncomputable section

theorem actual_preSpec : ∃ f:WF, WRep f ∧ PreExact f := by
  obtain ⟨t,ht,hT⟩:=ControllerTimedNative.serialize_rep_exact
  let c:=ControllerTwoClockTable.serialize
  let r:=ControllerSearchWrapFull1068.serialize
  refine ⟨compile t c r,compile_rep _ _ _ ht ControllerTwoClockTable.serialize_rep
    ControllerSearchWrapFull1068.serialize_rep,?_⟩
  apply compile_exact _ _ _ hT
  · exact ControllerTwoClockTable.serialize_exact
  · exact ControllerSearchWrapFull1068.serialize_exact

theorem literal_from_PCM (pcm:PCM V FP PS H PC)(hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)):=by
  obtain ⟨f,hf,he⟩:=actual_preSpec
  exact PCMOnlyPreSpec1067.literal_from_preSpec pcm f hf he hn
/-- The negative standard endpoint is discharged by the repository's
actual conventional PneqNP, leaving precisely PCM as the additional
mathematical hypothesis. -/
theorem literal_from_conventional_PneqNP_PCM (pcm:PCM V FP PS H PC)
    (hne:PNP.Complexity.PneqNP):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=
  literal_from_PCM pcm (ConventionalNative1068.conventional_PneqNP_implies_no_native_clocked hne)
#print axioms literal_from_conventional_PneqNP_PCM
#print axioms actual_preSpec
#print axioms literal_from_PCM
end
end ATG.PaperII.PCMOnlyMathematical1068
