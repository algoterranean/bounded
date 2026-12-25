import PaperIIPCMLCCSourceBridge
import PaperIISaturatedSourceHull

/-! Instantiation of the actual coordinate Problem from the effective PCM
family. The sole remaining *source implementation* interface is the exact
native negative checker for each pair, with its report adequacy and timing;
no compatibility, coverage or fair schedule is an additional assumption. -/
namespace ATG.PaperII.PCMSourceProblem
open PaperI.Native SourceModel PCMSourceNormalization PCMLCCSourceBridge
open SourceLCC SaturatedSourceHull FiniteFairIndices PCMClosure PCMEnum PCMFiniteModel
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

structure NegativeImplementation where
  R : (Nat×Nat)→NegativeFamily
  sem : ∀ i x p T,value (familyAt p.1) x=value (familyAt i) x →
    rawV (value (familyAt i) x) (value (familyAt p.2) x)≠true →
    (checkOK ((R p).negativeCode x) ((R p).report x (value (familyAt i) x) T) ↔
      sourceNeg x (value (familyAt i) x) (value (familyAt p.2) x)=true)
  ready : ∀ i x p,p∈scheduled x → let T:=elected familyAt familyAt R (scheduled x) x (value (familyAt i) x)
    value (familyAt p.1) x=value (familyAt i) x →
    rawV (value (familyAt i) x) (value (familyAt p.2) x)≠true →
    ((R p).report x (value (familyAt i) x) T).ticks≤T →
      checkReady ((R p).negativeCode x) (value (familyAt i) x) T ((R p).report x (value (familyAt i) x) T)
  time : ∀ i p x T,((R p).report x (value (familyAt i) x) T).ticks≤
    (R p).coeff*(x.length+2)^(R p).degree

def actualProblem (U:Ultrafilter Nat)
    (hu:∀ K,(sourceLarge U).mem (fun x=>K≤x.length))
    (h:LCC (sourceLarge U) (fun j x=>value (familyAt j) x)
      (fun j x=>value (familyAt j) x) rawV sourceNeg)
    (N:NegativeImplementation):Problem where
  U:=sourceLarge U
  g:=familyAt
  h:=familyAt
  R:=N.R
  neg:=sourceNeg
  pairs:=scheduled
  default:=false
  compatible:=h
  unbounded:=hu
  fair:=scheduled_fair U hu
  negSem:=N.sem
  negReady:=N.ready
  negTime:=N.time

theorem exists_actual_problem (pcm:PCM V FP PS H PC) (N:NegativeImplementation):
    ∃ P:Problem,P.g=familyAt ∧ P.h=familyAt ∧ P.neg=sourceNeg ∧ P.pairs=scheduled:=by
  obtain ⟨U,hu,h⟩:=source_pcm_lcc pcm
  exact ⟨actualProblem U hu h N,rfl,rfl,rfl,rfl⟩

#print axioms scheduled_fair
#print axioms actualProblem
#print axioms exists_actual_problem
end ATG.PaperII.PCMSourceProblem
