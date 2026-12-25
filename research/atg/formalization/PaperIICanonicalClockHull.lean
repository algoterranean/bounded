import PaperIICanonicalClockNative
import PaperIIPCMConditionalLiteral1062
/-! The variable capped clock is derived using genuine CN formed
bounded recursion, which is already a premise of the literal theorem.
No separate clock representative is required. -/
set_option maxHeartbeats 1000000
namespace ATG.PaperII.CanonicalClockNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMTraceDims PCMWordCompFull
open CanonicalTraceCrop SourceNativeClosure SourceMarkerClosure SaturatedSourceHull
open SourceModel SourceRecRemaining
open CanonicalRecords CanonicalBounded

def baseInput (w:Word):Word:=List.replicate ((nth 1 (left w)).length+2) true
theorem baseInput_rep:WRep baseInput:=by
  let f:=fun w=>List.replicate (nth 1 (left w)).length true
  have hf:WRep f:=wordComp _ (fun w=>nth 1 (left w)) ProducerBasic.unary_rep
    (wordComp _ left (nth_rep 1) PCMLeft.left_rep)
  have he:baseInput=(fun w=>f w++[true,true]):=by
    funext w
    simp [baseInput,f,List.replicate_add]
  rw [he]
  exact ProducerClockFields.append_rep _ _ hf (ProducerBasic.const_rep _)

def timeInput (w:Word):Word:=CanonicalTimeNative.timeWord .decision (left w)
theorem timeInput_rep:WRep timeInput:=wordComp _ left (CanonicalTimeNative.timeWord_rep .decision) PCMLeft.left_rep
def clockInput (w:Word):Word:=packFields [baseInput,timeInput,right] w
theorem clockInput_rep:WRep clockInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact baseInput_rep
  · exact timeInput_rep
  · exact PCMRight.right_rep

theorem clockInput_exact (A:Code) (F:Word) (B d:Nat) (hA:Loader.Legal .decision A):
    clockInput (pairRaw (data A.q F B (traceWord A F B) 0) (U d))=
      ConePack.encode [U (F.length+2),U (boundedTime A F B),U d] :=by
  unfold clockInput packFields
  simp only [List.map_cons,List.map_nil,right_pair,baseInput,timeInput,left_pair]
  have hF:nth 1 (data A.q F B (traceWord A F B) 0)=F:=nth_encode _ _ (by simp)
  rw [hF,CanonicalTimeNative.timeWord_exact A F B hA]
  rfl

theorem clock_name_from_full_data (P:Problem) (hg:Covers P.g) (hr:UniformRecursion)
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

structure ActualSimulatedRecords (P:Problem) : Prop where
  representedCode : Represented P.U P.g (fun x=>Loader.markedCode .decision (code P x))
  fullBoundedData : ∀ i C D,Represented P.U P.g (fullData P i C D)

def simulatedRecords_of_recursion (P:Problem) (hg:Covers P.g) (hr:UniformRecursion)
    (S:ActualSimulatedRecords P):SimulatedRecords P:=
  ⟨S.representedCode,S.fullBoundedData,fun i C D=>clock_name_from_full_data P hg hr i C D (S.fullBoundedData i C D)⟩

#print axioms baseInput_rep
#print axioms clockInput_rep
#print axioms clockInput_exact
#print axioms clock_name_from_full_data
#print axioms simulatedRecords_of_recursion
end ATG.PaperII.CanonicalClockNative
