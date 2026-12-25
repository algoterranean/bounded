import PaperIIPCMIndexedHull
import PaperIICanonicalClockHull

/-! Exact record projection and formed clock recovery from the indexed
coordinate model's represented full bounded data. No independent clock
or trace-name assumption remains. -/
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMIndexedHull
open PaperI.Native PCMKernelClosure PCMTraceDims PCMRecordFields PCMRecordCompose PCMWordCompFull
open SourceNativeClosure SourceMarkerClosure SaturatedSourceHull SourceModel
open CanonicalRecords CanonicalBounded SourceRecRemaining
open CanonicalTraceCrop CanonicalClockNative
def fullData (P:IndexedProblem) (i C D:Nat) (x:Word):Word:=
  let A:=code P x
  let F:=value (P.g i) x
  let B:=SaturatedSourceHull.budget C D x
  data A.q F B (traceWord A F B) 0

theorem time_name_from_trace_data (P:IndexedProblem) (hg:Covers P.g) (i C D:Nat)
    (h:Represented P.U P.g (fullData P i C D)):
    RepresentedNat P.U P.g (timeName P i C D) :=by
  have hr:=wrep_closed P.U P.g hg _ (CanonicalTimeNative.timeWord_rep .decision) _ h
  apply rep_saturate P.U P.g hr
  apply P.U.mono _ P.U.whole
  intro x _
  change List.replicate (timeName P i C D x) true=
    CanonicalTimeNative.timeWord .decision (fullData P i C D x)
  have hA:Loader.Legal .decision (code P x):=SourceCodeBudget.source_code_legal _ _ _ _ _ _
  rw [fullData,CanonicalTimeNative.timeWord_exact (code P x) _ _ hA]
  rfl

theorem trace_name_from_trace_data (P:IndexedProblem) (hg:Covers P.g) (i C D:Nat)
    (h:Represented P.U P.g (fullData P i C D)):
    Represented P.U P.g (traceName P i C D) :=by
  have hr:=wrep_closed P.U P.g hg _ crop_rep _ h
  apply rep_saturate P.U P.g hr
  apply P.U.mono _ P.U.whole
  intro x _
  change traceName P i C D x=crop (fullData P i C D x)
  have hA:Loader.Legal .decision (code P x):=SourceCodeBudget.source_code_legal _ _ _ _ _ _
  rw [fullData,crop_exact (code P x) _ _ hA]
  rfl

theorem clock_name_from_full_data (P:IndexedProblem) (hg:Covers P.g) (hr:UniformRecursion)
    (i C D:Nat) (h:Represented P.U P.g (fullData P i C D)):
    Represented P.U P.g (clockName P i C D) :=by
  obtain ⟨f,hf,he⟩:=clock_from_formed_recursion hr
  have hD:=SourceDegree.degree_rep P.U P.g hg
  have hrep:=binary_closed P.U P.g hg (fun w=>f (clockInput w))
    (wordComp f clockInput hf clockInput_rep) _ _ h hD
  apply rep_saturate P.U P.g hrep
  apply P.U.mono _ P.U.whole
  intro x _
  have hA:Loader.Legal .decision (code P x):=SourceCodeBudget.source_code_legal _ _ _ _ _ _
  change clockName P i C D x=f (clockInput (pairRaw (fullData P i C D x) (U (degree x))))
  rw [fullData,clockInput_exact (code P x) _ _ _ hA,he]
  rfl

structure ActualSimulatedRecords (P:IndexedProblem) : Prop where
  representedCode : Represented P.U P.g (fun x=>Loader.markedCode .decision (code P x))
  fullBoundedData : ∀ i C D,Represented P.U P.g (fullData P i C D)


def indexedRecordClosure (P:IndexedProblem) (hg:Covers P.g) (hh:Covers P.h)
    (hr:UniformRecursion) (S:ActualSimulatedRecords P):CanonicalClosure P :=
  ⟨(covered_pair P.U P.g P.h hg hh).1,(covered_pair P.U P.g P.h hg hh).2,
    S.representedCode,SourceDegree.degree_rep P.U P.g hg,
    fun i C D=>time_name_from_trace_data P hg i C D (S.fullBoundedData i C D),
    fun i C D=>trace_name_from_trace_data P hg i C D (S.fullBoundedData i C D),
    fun i C D=>clock_name_from_full_data P hg hr i C D (S.fullBoundedData i C D)⟩

#print axioms time_name_from_trace_data
#print axioms trace_name_from_trace_data
#print axioms clock_name_from_full_data
#print axioms indexedRecordClosure
end ATG.PaperII.PCMIndexedHull
