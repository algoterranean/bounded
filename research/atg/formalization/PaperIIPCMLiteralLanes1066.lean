import PaperIIPCMFairScan1065
/-! Negative physical checker need only run on the matching generated
key, exactly as IndexedProblem.negReady requires. Its stable report
can be built by simulating that actual matching input, independently
of irrelevant queried F. This is essential for a fixed-lane runtime
bound; requiring all arbitrary F to be scanned would be too strong. -/
set_option maxHeartbeats 1500000
namespace ATG.PaperII.PCMLiteralLanes1066
open PaperI.Native Loader SourceModel SourceMarkerClosure SourceLCC
open PCMCanonicalLaneLCC PCMCanonicalLaneProblem PCMSourceCoverage PCMFixedLaneSource PCMSourceNormalization
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open PCMIndexedPrefix PCMIndexedHull PCMLCCSourceBridge
open FiniteFairIndices SaturatedSourceHull DynamicConfigIndexFull DynamicStages DynamicLCC
open PCMKernelClosure SourceNativeClosure PCMWordCompFull PCMFairScan1065
open PCMFairController1065 (CofinalRank rank_fair)
open StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2
open Filter
abbrev Bits := PaperI.Native.Bits

/-- Actual full accepted original certificate lane, not the stricter
canonical producer-only subset. The external ordinal is retained. -/
def literalNeg (j:Nat)(x F c:Bits):Bool:=sourceLane (Nat.unpair j).1 x F c

private theorem indexed_of_lane (L:Large Bits) (g:Nat→Bits→Bits)
    (neg:Bits→Bits→Bits→Bool) (lane:Nat→Bits→Bits→Bits→Bool)
    (hC:Compatible L g g rawV neg)
    (hS:∀ r x F c,lane r x F c=true→neg x F c=true)
    (hCov:∀ i,(∃ a,L.mem (fun x=>rawV (g i x) (g a x)=true)) ∨
      (∃ r b,L.mem (fun x=>lane r x (g i x) (g b x)=true))) :
    IndexedLCC L g (fun j=>g (Nat.unpair j).2)
      (fun j=>lane (Nat.unpair j).1):=by
  refine ⟨?_,?_⟩
  · intro i j l
    apply L.mono _ (hC i (Nat.unpair j).2 (Nat.unpair l).2)
    intro x hx hh
    exact hx ⟨hh.1,hS (Nat.unpair l).1 x (g i x) (g (Nat.unpair l).2 x) hh.2⟩
  · intro i
    rcases hCov i with ⟨a,ha⟩|⟨r,b,hb⟩
    · refine ⟨Nat.pair 0 a,0,L.mono ?_ ha⟩
      intro x hx
      left
      simp only [tagV,tagG,tagH,Nat.unpair_pair]
      exact hx
    · refine ⟨0,Nat.pair r b,L.mono ?_ hb⟩
      intro x hx
      right
      simp only [tagR,tagG,tagH,Nat.unpair_pair]
      exact hx

theorem literal_lane_lcc (pcm:PCM V FP PS H PC):
    ∃ U:Ultrafilter Nat,(∀ K,(sourceLarge U).mem (fun x=>K≤x.length)) ∧
    IndexedLCC (sourceLarge U) (fun i x=>value (sourceAt i) x)
      (fun j x=>value (laneH j) x) literalNeg:=by
  obtain ⟨U,hu,hL,hcov⟩:=source_fixed_lane_lcc pcm
  refine ⟨U,hu,?_⟩
  exact indexed_of_lane (sourceLarge U) (fun i x=>value (sourceAt i) x)
    sourceNeg sourceLane hL.1 source_lane_sound hcov

structure LiteralLanes where
  R : (Nat×Nat)→NegativeFamily
  sem : ∀ i x p T,value (familyAt p.1) x=value (familyAt i) x →
    rawV (value (familyAt i) x) (value (laneH p.2) x)≠true →
    (checkOK ((R p).negativeCode x) ((R p).report x (value (familyAt i) x) T) ↔
      literalNeg p.2 x (value (familyAt i) x) (value (laneH p.2) x)=true)
  ready : ∀ p x F T,value (familyAt p.1) x=F →
    ((R p).report x F T).ticks≤T →
    checkReady ((R p).negativeCode x) F T ((R p).report x F T)
  time : ∀ i p x T,((R p).report x (value (familyAt i) x) T).ticks≤
    (R p).coeff*(x.length+2)^(R p).degree

def fairProblem (U:Ultrafilter Nat)
    (hu:∀ K,(sourceLarge U).mem (fun x=>K≤x.length))
    (h:IndexedLCC (sourceLarge U) (fun j x=>value (familyAt j) x)
      (fun j x=>value (laneH j) x) literalNeg)
    (N:LiteralLanes) (rank:Bits→Nat) (hr:CofinalRank rank):IndexedProblem where
  U:=sourceLarge U
  g:=familyAt
  h:=laneH
  R:=N.R
  neg:=literalNeg
  pairs:=fun x=>squarePrefix (rank x)
  default:=false
  compatible:=h
  unbounded:=hu
  fair:=rank_fair U hu rank hr
  negSem:=N.sem
  negReady i x p _ he _ hh:=N.ready p x _ _ he hh
  negTime:=N.time

def controllerWord (N:LiteralLanes) (rank:Bits→Nat) (x:Bits):Bits :=
  markedCode .decision (SourceCodeBudget.sourceCode familyAt laneH N.R (squarePrefix (rank x)) x false)

theorem controller_rep (U:Ultrafilter Nat) (N:LiteralLanes) (rank:Bits→Nat)
    (R:Routine) (h:∀ m,value R (physical m)=controllerWord N rank (physical m)):
    Represented (sourceLarge U) familyAt (controllerWord N rank):=by
  obtain ⟨j,hj⟩:=sourceCovers R
  refine ⟨j,?_⟩
  change (asLarge U).mem (fun m=>controllerWord N rank (physical m)=value (familyAt j) (physical m))
  exact (asLarge U).mono (fun m _=>(h m).symm.trans (hj (physical m)).symm) (asLarge U).whole

theorem literal_fair_wrep (pcm:PCM V FP PS H PC)
    (N:LiteralLanes) (rank:Bits→Nat) (hr:CofinalRank rank)
    (f:Bits→Bits) (hf:WRep f)
    (he:∀ m,f (physical m)=controllerWord N rank (physical m))
    (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=by
  obtain ⟨R,hR⟩:=wrep_has_routine _ hf
  obtain ⟨U,hu,h⟩:=literal_lane_lcc pcm
  let P:=fairProblem U hu h N rank hr
  exact literal_of_code P sourceCovers laneH_covers (controller_rep U N rank R (fun m=>(hR _).trans (he m))) hn

structure Candidate (N:LiteralLanes) where
  ready : Word→Bool
  output : Word→Word
  ready_rep : BRep ready
  output_rep : WRep output
  zero_ready : ∀ x,ready (input x 0)=true
  exact : ∀ m k,ready (input (physical m) k)=true →
    output (input (physical m) k)=controllerWord N (fun _=>k) (physical m)
  eventual : ∀ k,∃ M,∀ m≥M,ready (input (physical m) k)=true

def selected (N:LiteralLanes)(C:Candidate N)(x:Word):Word:=
  C.output (input x (rank C.ready x))

theorem selected_rep (N:LiteralLanes)(C:Candidate N):WRep (selected N C):=
  wordComp C.output _ C.output_rep
    (PCMPairFull.pair _ _ (rank_rep C.ready C.ready_rep) PCMIdentity.identity_rep)

theorem selected_exact (N:LiteralLanes)(C:Candidate N)(m:Nat):
    selected N C (physical m)=controllerWord N (rank C.ready) (physical m):=by
  unfold selected
  exact C.exact m (rank C.ready (physical m))
    (chosen_ready C.ready (physical m) _ (C.zero_ready _))

theorem literal_candidate (pcm:PCM V FP PS H PC)
    (N:LiteralLanes)(C:Candidate N)(hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=
  literal_fair_wrep pcm N (rank C.ready) (rank_cofinal _ C.eventual)
    (selected N C) (selected_rep N C) (selected_exact N C) hn

#print axioms indexed_of_lane
#print axioms literal_lane_lcc
#print axioms fairProblem
#print axioms controller_rep
#print axioms literal_fair_wrep
#print axioms selected_rep
#print axioms selected_exact
#print axioms literal_candidate
end ATG.PaperII.PCMLiteralLanes1066
