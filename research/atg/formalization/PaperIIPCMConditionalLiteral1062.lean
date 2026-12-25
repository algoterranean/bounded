import PaperIIPCMSourceProblem
import PaperIICanonicalRecordsReduced1062
import PaperIISourceRecRemaining
/-! Exact end-to-end residual signature for the literal sorted
conditional independence theorem. Every remaining assumption is named
and only the actual LCC/negative checker, canonical bounded simulation
and genuine formed recursion are involved. No identification with
arbitrary external theories or any proof of PCM is asserted. -/
namespace ATG.PaperII.PCMConditionalLiteral1062
open PCMSourceProblem PCMLCCSourceBridge PCMSourceNormalization PCMSourceCoverage
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open SourceRecRemaining CanonicalTraceCrop SourceModel SaturatedSourceHull
open ATG.PaperII.LiteralNativeSentence ATG.PaperII.StandardNativeDecision
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2

theorem literal_from_actual_model (pcm:PCM V FP PS H PC)
    (N:NegativeImplementation)
    (rec:UniformRecursion)
    (S:∀ U hu h,SimulatedRecords (actualProblem U hu h N))
    (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=by
  obtain ⟨U,hu,h⟩:=source_pcm_lcc pcm
  let P:=actualProblem U hu h N
  have hg:SourceMarkerClosure.Covers P.g:=sourceCovers
  have hh:SourceMarkerClosure.Covers P.h:=sourceCovers
  exact literal_of_recursion P hg hh rec (actualRemainingRecords P hg (S U hu h)) hn

#print axioms literal_from_actual_model
end ATG.PaperII.PCMConditionalLiteral1062
