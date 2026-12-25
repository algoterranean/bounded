import PaperIIDynamicConfigIndex
import PaperIIDynamicStepEmitExact
import PaperIIDynamicTraceHull
set_option maxHeartbeats 400000
namespace ATG.PaperII.DynamicConfigIndexFull
open PaperI.Native PCMKernelClosure
open DynamicTraceAssembly
open SourceModel SourceMarkerClosure SaturatedSourceHull PCMIndexedHull
open Loader (markedCode Legal)
noncomputable section

/-- The complete literal variable-code configuration-at-index kernel,
with the actual native step theorem discharged. -/
theorem actualRowAt_native : ∃ f:Word→Word,WRep f ∧ ActualRowAt f:=by
  obtain ⟨f,hf,he⟩:=DynamicConfigIndex.configIndex_native DynamicStepEmit.emit_exact
  exact ⟨f,hf,he⟩

theorem actualFullData (P:IndexedProblem)(hg:Covers P.g)
    (hCode:Represented P.U P.g (fun x=>markedCode .decision (PCMIndexedHull.code P x)))
    (i C D:Nat):Represented P.U P.g (PCMIndexedHull.fullData P i C D):=by
  obtain ⟨f,hf,he⟩:=actualRowAt_native
  exact indexedFullData_from_rowAt P hg f hf he hCode i C D

/-- All actual full bounded record production follows from represented
common controller code, with no separate trace-production hypothesis. -/
theorem actualSimulatedRecords (P:IndexedProblem)(hg:Covers P.g)
    (hCode:Represented P.U P.g (fun x=>markedCode .decision (PCMIndexedHull.code P x))):
    PCMIndexedHull.ActualSimulatedRecords P:=by
  obtain ⟨f,hf,he⟩:=actualRowAt_native
  exact indexedSimulatedRecords_from_rowAt P hg f hf he hCode

theorem canonicalClosure_of_code (P:IndexedProblem)(hg:Covers P.g)(hh:Covers P.h)
    (hCode:Represented P.U P.g (fun x=>markedCode .decision (PCMIndexedHull.code P x))):
    PCMIndexedHull.CanonicalClosure P:=
  indexedRecordClosure P hg hh SourceCNComplete.recursion_native (actualSimulatedRecords P hg hCode)

open LiteralNativeSentence LiteralStandardSeparation StandardNativeDecision
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2

theorem literal_of_code (P:IndexedProblem)(hg:Covers P.g)(hh:Covers P.h)
    (hCode:Represented P.U P.g (fun x=>markedCode .decision (PCMIndexedHull.code P x)))
    (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)):=
  indexed_literal P (canonicalClosure_of_code P hg hh hCode) hg SourceCNComplete.recursion_native hn

#print axioms canonicalClosure_of_code
#print axioms literal_of_code
#print axioms actualRowAt_native
#print axioms actualFullData
#print axioms actualSimulatedRecords
end
end ATG.PaperII.DynamicConfigIndexFull
