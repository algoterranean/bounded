import PaperIIPCMCanonicalLaneProblem
import PaperIIDynamicConfigIndexFull
/-! Exact residual theorem after unconditional actual native formed
operation, fixed-r PCM lane, negative reporter, and dynamic canonical
record construction. Only representation of the actual common
controller code (besides the mathematical PCM and standard negative
SAT-clock hypothesis) remains. No assumed trace producer or source
recursion compiler. -/
namespace ATG.PaperII.PCMOnlyController1064
open PaperI.Native PCMCanonicalLaneProblem PCMCanonicalLaneLCC PCMIndexedHull
open PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open SourceModel SourceMarkerClosure SaturatedSourceHull
open PCMSourceCoverage DynamicConfigIndexFull
open StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2

theorem literal_from_pcm_controller (pcm:PCM V FP PS H PC)
    (hCode:∀ U hu h,let P:=actualIndexedProblem U hu h actualNegativeImplementation
      Represented P.U P.g (fun x=>Loader.markedCode .decision (PCMIndexedHull.code P x)))
    (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=by
  obtain ⟨U,hu,h⟩:=canonical_lane_lcc pcm
  let P:=actualIndexedProblem U hu h actualNegativeImplementation
  have hg:Covers P.g:=sourceCovers
  have hh:Covers P.h:=laneH_covers
  exact literal_of_code P hg hh (hCode U hu h) hn

#print axioms literal_from_pcm_controller
end ATG.PaperII.PCMOnlyController1064
