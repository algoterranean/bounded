import PaperIIPCMOnlyController1064
import PaperIISourceNativeClosure
/-! The final common controller may enumerate a slowly growing square
prefix; the length of this prefix need not be equal to the coordinate
length. Source-model fairness requires only cofinality and not a
uniform polynomial bound on the execution of all its stages. -/
namespace ATG.PaperII.PCMFairController1065
open PaperI.Native Loader SourceModel SourceMarkerClosure SourceLCC
open PCMCanonicalLaneLCC PCMCanonicalLaneProblem PCMCanonicalNegativeFamily
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker PCMSourceCoverage
open PCMIndexedPrefix PCMIndexedHull PCMLCCSourceBridge
open FiniteFairIndices SaturatedSourceHull DynamicConfigIndexFull DynamicStages DynamicLCC
open PCMKernelClosure SourceNativeClosure
open StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2
open Filter
abbrev Bits := PaperI.Native.Bits

/-- The ordinary coordinate model only needs the complete negative
checker to be correct and ready at any sufficiently long supplied
horizon. Unlike a fixed schedule interface, this is compatible with
every bounded fair descriptor-enumeration schedule. -/
structure GlobalLanes where
  R : (Nat×Nat)→NegativeFamily
  sem : ∀ i x p T,value (familyAt p.1) x=value (familyAt i) x →
    rawV (value (familyAt i) x) (value (laneH p.2) x)≠true →
    (checkOK ((R p).negativeCode x) ((R p).report x (value (familyAt i) x) T) ↔
      canonicalNeg p.2 x (value (familyAt i) x) (value (laneH p.2) x)=true)
  ready : ∀ p x F T,((R p).report x F T).ticks≤T →
    checkReady ((R p).negativeCode x) F T ((R p).report x F T)
  time : ∀ i p x T,((R p).report x (value (familyAt i) x) T).ticks≤
    (R p).coeff*(x.length+2)^(R p).degree

noncomputable def fixedLanes : GlobalLanes where
  R:=actualNegativeImplementation.R
  sem:=actualNegativeImplementation.sem
  ready p x F T h:=lane_ready (Nat.unpair p.2).1 (familyAt p.1) (laneH p.2) x F T h
  time:=actualNegativeImplementation.time

/-- Cofinality only on the genuine unary source coordinates, not on
arbitrary input words. This permits total bounded generators with a
canonical fallback for all nonunary inputs. -/
def CofinalRank (rank:Bits→Nat) : Prop :=
  ∀ k,∃ M,∀ m≥M,k≤rank (physical m)

theorem rank_fair (U:Ultrafilter Nat)
    (hu:∀ K,(sourceLarge U).mem (fun x=>K≤x.length))
    (rank:Bits→Nat) (hr:CofinalRank rank):
    ∀ k,(sourceLarge U).mem (fun x=>∃ tail,squarePrefix (rank x)=squarePrefix k++tail):=by
  intro k
  obtain ⟨M,hM⟩:=hr k
  have hm:(sourceLarge U).mem (fun x=>M≤x.length):=hu M
  change (asLarge U).mem (fun m=>∃ tail,squarePrefix (rank (physical m))=squarePrefix k++tail)
  change (asLarge U).mem (fun m=>M≤(physical m).length) at hm
  apply (asLarge U).mono _ hm
  intro m h
  exact nested_prefix k (rank (physical m)) (hM m (by simpa [physical] using h))

def fairProblem (U:Ultrafilter Nat)
    (hu:∀ K,(sourceLarge U).mem (fun x=>K≤x.length))
    (h:IndexedLCC (sourceLarge U) (fun j x=>value (familyAt j) x)
      (fun j x=>value (laneH j) x) canonicalNeg)
    (N:GlobalLanes) (rank:Bits→Nat) (hr:CofinalRank rank):IndexedProblem where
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
  negReady i x p _ _ _ hh:=N.ready p x _ _ hh
  negTime:=N.time

def controllerWord (N:GlobalLanes) (rank:Bits→Nat) (x:Bits):Bits :=
  markedCode .decision (SourceCodeBudget.sourceCode familyAt laneH N.R (squarePrefix (rank x)) x false)

theorem fair_code (U:Ultrafilter Nat)
    (hu:∀ K,(sourceLarge U).mem (fun x=>K≤x.length))
    (h:IndexedLCC (sourceLarge U) (fun j x=>value (familyAt j) x)
      (fun j x=>value (laneH j) x) canonicalNeg)
    (N:GlobalLanes) (rank:Bits→Nat) (hr:CofinalRank rank):
    (fun x=>markedCode .decision (PCMIndexedHull.code (fairProblem U hu h N rank hr) x))=
      controllerWord N rank:=rfl

/-- The chosen controller routine need only emit exactly the marked
compiled code on unary source inputs. Its total stopping bound follows
from its genuine Routine field; arbitrary coordinate values are not
silently assumed computable. -/
theorem controller_rep (U:Ultrafilter Nat) (N:GlobalLanes) (rank:Bits→Nat)
    (R:Routine) (h:∀ m,value R (physical m)=controllerWord N rank (physical m)):
    Represented (sourceLarge U) familyAt (controllerWord N rank):=by
  obtain ⟨j,hj⟩:=sourceCovers R
  refine ⟨j,?_⟩
  change (asLarge U).mem (fun m=>controllerWord N rank (physical m)=value (familyAt j) (physical m))
  exact (asLarge U).mono (fun m _=>(h m).symm.trans (hj (physical m)).symm) (asLarge U).whole

theorem literal_fair_controller (pcm:PCM V FP PS H PC)
    (N:GlobalLanes) (rank:Bits→Nat) (hr:CofinalRank rank)
    (R:Routine) (hR:∀ m,value R (physical m)=controllerWord N rank (physical m))
    (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=by
  obtain ⟨U,hu,h⟩:=canonical_lane_lcc pcm
  let P:=fairProblem U hu h N rank hr
  exact literal_of_code P sourceCovers laneH_covers (controller_rep U N rank R hR) hn

/-- A uniformly represented generator suffices; it may be separately
constructed with a bounded fair history scheduler. No dependence on
the chosen nonprincipal ultrafilter is needed. -/
theorem literal_fair_wrep (pcm:PCM V FP PS H PC)
    (N:GlobalLanes) (rank:Bits→Nat) (hr:CofinalRank rank)
    (f:Bits→Bits) (hf:WRep f)
    (he:∀ m,f (physical m)=controllerWord N rank (physical m))
    (hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=by
  obtain ⟨R,hR⟩:=wrep_has_routine _ hf
  exact literal_fair_controller pcm N rank hr R (fun m=>(hR (physical m)).trans (he m)) hn

#print axioms fixedLanes
#print axioms rank_fair
#print axioms fairProblem
#print axioms fair_code
#print axioms controller_rep
#print axioms literal_fair_controller
#print axioms literal_fair_wrep
end ATG.PaperII.PCMFairController1065
