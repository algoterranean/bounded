import PaperIIPCMIOUSActual1068
import PaperIIPCMOnlyMathematical1068
set_option maxHeartbeats 600000
namespace ATG.PaperII.PCMIOUSIndependence1068
open PaperI.Native PCMClosure PCMClockedChecker
open LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2

/-- Paper II's alternative native IO-US hypothesis implies the same
checker-formulated literal VPV independence, conditional only on the
two mathematical hypotheses. No compiler, mask, partial-program,
certificate, trace-hull, or controller implementation premise. -/
theorem literal_from_conventional_PneqNP_IOUS
    (io:IOUS V FP H)(hne:PNP.Complexity.PneqNP):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=
  PCMOnlyMathematical1068.literal_from_conventional_PneqNP_PCM
    (PCMIOUSActual1068.actual_ious_implies_pcm io) hne

#print axioms literal_from_conventional_PneqNP_IOUS
end ATG.PaperII.PCMIOUSIndependence1068
