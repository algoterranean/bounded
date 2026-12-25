import PaperIIControllerNegativeKernel1067
import PaperIIPCMRawFrameLiteralLanes

/-! Exact current residual flagship: only the real uniform ordinary
preSpec serializer (degree-dependent clock, actual timed simulator
and draining wrapper) remains as an implementation premise. The
negative family, physical reports, all descriptor and fair code
assembly and actual literal model are discharged. The external
mathematical PCM and native SAT lower premise remain explicit. -/
set_option maxHeartbeats 500000
namespace ATG.PaperII.PCMOnlyPreSpec1067
open PaperI.Native PCMKernelClosure ControllerWordOps ControllerSourceAtFinish
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2

theorem literal_from_preSpec (pcm:PCM V FP PS H PC)
    (f:WF)(hf:WRep f)(he:PreExact f)(hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)):=by
  obtain ⟨P,d,HP,hc⟩:=PCMRawFrameLiteralLanes.actual_exists
  exact ControllerNegativeKernel1067.literal_pre_and_lanes pcm P
    (PCMRawFrameLiteralLanes.lanes P d HP) hc f hf he hn

#print axioms literal_from_preSpec
end ATG.PaperII.PCMOnlyPreSpec1067
