import PaperIIPCMCanonicalLaneLCC
import PaperIIPCMIndexedRecords
import PaperIIPCMCanonicalNegativeFamily
import PaperIISourceCNComplete

/-! Instantiation of the actual coordinate Problem from the effective PCM
family. The formerly separate negative implementation interface is now concretely supplied by the verified fixed-lane native family. Compatibility, coverage, fairness and formed recursion are not additional assumptions. -/
namespace ATG.PaperII.PCMCanonicalLaneProblem
open PaperI.Native SourceModel PCMSourceNormalization PCMLCCSourceBridge PCMSourceCoverage
open PCMCanonicalLaneLCC PCMIndexedHull PCMIndexedPrefix SourceLCC FiniteFairIndices PCMClosure PCMEnum PCMFiniteModel
open PCMClockedChecker PCMKernelClosure PCMFinite
open DynamicStages DynamicLCC SourceStageAdequacy
open Filter

abbrev familyAt := PCMSourceNormalization.sourceAt

def scheduled (x:PaperI.Native.Bits):List (Nat×Nat):=squarePrefix x.length

theorem scheduled_fair (U:Ultrafilter Nat)
    (hu:∀ K,(sourceLarge U).mem (fun x=>K≤x.length)):
    ∀ k,(sourceLarge U).mem (fun x=>∃ tail,scheduled x=squarePrefix k++tail):=by
  intro k
  exact (sourceLarge U).mono (fun x hx=>nested_prefix k x.length hx) (hu k)

structure IndexedNegativeImplementation where
  R : (Nat×Nat)→NegativeFamily
  sem : ∀ i x p T,value (familyAt p.1) x=value (familyAt i) x →
    rawV (value (familyAt i) x) (value (laneH p.2) x)≠true →
    (checkOK ((R p).negativeCode x) ((R p).report x (value (familyAt i) x) T) ↔
      canonicalNeg p.2 x (value (familyAt i) x) (value (laneH p.2) x)=true)
  ready : ∀ i x p,p∈scheduled x → let T:=elected familyAt laneH R (scheduled x) x (value (familyAt i) x)
    value (familyAt p.1) x=value (familyAt i) x →
    rawV (value (familyAt i) x) (value (laneH p.2) x)≠true →
    ((R p).report x (value (familyAt i) x) T).ticks≤T →
      checkReady ((R p).negativeCode x) (value (familyAt i) x) T ((R p).report x (value (familyAt i) x) T)
  time : ∀ i p x T,((R p).report x (value (familyAt i) x) T).ticks≤
    (R p).coeff*(x.length+2)^(R p).degree

open PCMCanonicalNegativeFamily PCMCanonicalLaneSource

noncomputable def actualNegativeImplementation : IndexedNegativeImplementation where
  R p:=laneFamily (Nat.unpair p.2).1 (familyAt p.1) (laneH p.2)
  sem i x p T he _:=by
    rw [lane_verdict]
    rw [←he]
    rfl
  ready i x p _ _ _ h:=lane_ready (Nat.unpair p.2).1 (familyAt p.1) (laneH p.2) x _ _ h
  time i p x T:=lane_time (Nat.unpair p.2).1 (familyAt p.1) (laneH p.2) x _ T

def actualIndexedProblem (U:Ultrafilter Nat)
    (hu:∀ K,(sourceLarge U).mem (fun x=>K≤x.length))
    (h:IndexedLCC (sourceLarge U) (fun j x=>value (familyAt j) x)
      (fun j x=>value (laneH j) x) canonicalNeg)
    (N:IndexedNegativeImplementation):IndexedProblem where
  U:=sourceLarge U
  g:=familyAt
  h:=laneH
  R:=N.R
  neg:=canonicalNeg
  pairs:=scheduled
  default:=false
  compatible:=h
  unbounded:=hu
  fair:=scheduled_fair U hu
  negSem:=N.sem
  negReady:=N.ready
  negTime:=N.time

open SourceMarkerClosure SourceRecRemaining StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2

theorem literal_from_indexed_model (pcm:PCM V FP PS H PC)
    (N:IndexedNegativeImplementation) (hr:UniformRecursion)
    (S:∀ U hu h,ActualSimulatedRecords (actualIndexedProblem U hu h N))
    (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=by
  obtain ⟨U,hu,h⟩:=canonical_lane_lcc pcm
  let P:=actualIndexedProblem U hu h N
  have hg:Covers P.g:=sourceCovers
  have hh:Covers P.h:=laneH_covers
  exact indexed_literal P (indexedRecordClosure P hg hh hr (S U hu h)) hg hr hn

theorem literal_actual_lanes (pcm:PCM V FP PS H PC)
    (S:∀ U hu h,ActualSimulatedRecords (actualIndexedProblem U hu h actualNegativeImplementation))
    (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=
  literal_from_indexed_model pcm actualNegativeImplementation SourceCNComplete.recursion_native S hn

#print axioms actualNegativeImplementation
#print axioms literal_actual_lanes
#print axioms scheduled_fair
#print axioms actualIndexedProblem
#print axioms literal_from_indexed_model
end ATG.PaperII.PCMCanonicalLaneProblem
