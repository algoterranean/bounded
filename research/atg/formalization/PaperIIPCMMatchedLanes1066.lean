import PaperIIPCMFairScan1065
/-! Negative physical checker need only run on the matching generated
key, exactly as IndexedProblem.negReady requires. Its stable report
can be built by simulating that actual matching input, independently
of irrelevant queried F. This is essential for a fixed-lane runtime
bound; requiring all arbitrary F to be scanned would be too strong. -/
set_option maxHeartbeats 550000
namespace ATG.PaperII.PCMMatchedLanes1066
open PaperI.Native Loader SourceModel SourceMarkerClosure SourceLCC
open PCMCanonicalLaneLCC PCMCanonicalLaneProblem PCMSourceCoverage
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open PCMIndexedPrefix PCMIndexedHull PCMLCCSourceBridge
open FiniteFairIndices SaturatedSourceHull DynamicConfigIndexFull DynamicStages DynamicLCC
open PCMKernelClosure SourceNativeClosure PCMWordCompFull PCMFairScan1065
open PCMFairController1065 (CofinalRank rank_fair)
open StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2
open Filter
abbrev Bits := PaperI.Native.Bits

structure MatchedLanes where
  R : (Nat×Nat)→NegativeFamily
  sem : ∀ i x p T,value (familyAt p.1) x=value (familyAt i) x →
    rawV (value (familyAt i) x) (value (laneH p.2) x)≠true →
    (checkOK ((R p).negativeCode x) ((R p).report x (value (familyAt i) x) T) ↔
      canonicalNeg p.2 x (value (familyAt i) x) (value (laneH p.2) x)=true)
  ready : ∀ p x F T,value (familyAt p.1) x=F →
    ((R p).report x F T).ticks≤T →
    checkReady ((R p).negativeCode x) F T ((R p).report x F T)
  time : ∀ i p x T,((R p).report x (value (familyAt i) x) T).ticks≤
    (R p).coeff*(x.length+2)^(R p).degree

def fromGlobal (N:PCMFairController1065.GlobalLanes):MatchedLanes:=
  ⟨N.R,N.sem,fun p x F T _=>N.ready p x F T,N.time⟩

def fairProblem (U:Ultrafilter Nat)
    (hu:∀ K,(sourceLarge U).mem (fun x=>K≤x.length))
    (h:IndexedLCC (sourceLarge U) (fun j x=>value (familyAt j) x)
      (fun j x=>value (laneH j) x) canonicalNeg)
    (N:MatchedLanes) (rank:Bits→Nat) (hr:CofinalRank rank):IndexedProblem where
  U:=sourceLarge U
  g:=familyAt
  h:=laneH
  R:=N.R
  neg:=canonicalNeg
  pairs:=fun x=>squarePrefix (rank x)
  default:=false
  compatible:=h
  unbounded:=hu
  fair:=rank_fair U hu rank hr
  negSem:=N.sem
  negReady i x p _ he _ hh:=N.ready p x _ _ he hh
  negTime:=N.time

def controllerWord (N:MatchedLanes) (rank:Bits→Nat) (x:Bits):Bits :=
  markedCode .decision (SourceCodeBudget.sourceCode familyAt laneH N.R (squarePrefix (rank x)) x false)

theorem controller_rep (U:Ultrafilter Nat) (N:MatchedLanes) (rank:Bits→Nat)
    (R:Routine) (h:∀ m,value R (physical m)=controllerWord N rank (physical m)):
    Represented (sourceLarge U) familyAt (controllerWord N rank):=by
  obtain ⟨j,hj⟩:=sourceCovers R
  refine ⟨j,?_⟩
  change (asLarge U).mem (fun m=>controllerWord N rank (physical m)=value (familyAt j) (physical m))
  exact (asLarge U).mono (fun m _=>(h m).symm.trans (hj (physical m)).symm) (asLarge U).whole

theorem literal_fair_wrep (pcm:PCM V FP PS H PC)
    (N:MatchedLanes) (rank:Bits→Nat) (hr:CofinalRank rank)
    (f:Bits→Bits) (hf:WRep f)
    (he:∀ m,f (physical m)=controllerWord N rank (physical m))
    (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=by
  obtain ⟨R,hR⟩:=wrep_has_routine _ hf
  obtain ⟨U,hu,h⟩:=canonical_lane_lcc pcm
  let P:=fairProblem U hu h N rank hr
  exact literal_of_code P sourceCovers laneH_covers (controller_rep U N rank R (fun m=>(hR _).trans (he m))) hn

structure Candidate (N:MatchedLanes) where
  ready : Word→Bool
  output : Word→Word
  ready_rep : BRep ready
  output_rep : WRep output
  zero_ready : ∀ x,ready (input x 0)=true
  exact : ∀ m k,ready (input (physical m) k)=true →
    output (input (physical m) k)=controllerWord N (fun _=>k) (physical m)
  eventual : ∀ k,∃ M,∀ m≥M,ready (input (physical m) k)=true

def selected (N:MatchedLanes)(C:Candidate N)(x:Word):Word:=
  C.output (input x (rank C.ready x))

theorem selected_rep (N:MatchedLanes)(C:Candidate N):WRep (selected N C):=
  wordComp C.output _ C.output_rep
    (PCMPairFull.pair _ _ (rank_rep C.ready C.ready_rep) PCMIdentity.identity_rep)

theorem selected_exact (N:MatchedLanes)(C:Candidate N)(m:Nat):
    selected N C (physical m)=controllerWord N (rank C.ready) (physical m):=by
  unfold selected
  exact C.exact m (rank C.ready (physical m))
    (chosen_ready C.ready (physical m) _ (C.zero_ready _))

theorem literal_candidate (pcm:PCM V FP PS H PC)
    (N:MatchedLanes)(C:Candidate N)(hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=
  literal_fair_wrep pcm N (rank C.ready) (rank_cofinal _ C.eventual)
    (selected N C) (selected_rep N C) (selected_exact N C) hn

#print axioms fromGlobal
#print axioms fairProblem
#print axioms controller_rep
#print axioms literal_fair_wrep
#print axioms selected_rep
#print axioms selected_exact
#print axioms literal_candidate
end ATG.PaperII.PCMMatchedLanes1066
