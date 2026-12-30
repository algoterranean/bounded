import StateFrames2465
import PaidClockContext2470
namespace ATG.PaperII.BatchState2465
open BatchPhysical2451 (statePayload)
open BatchRuntime2443 (sourceSeed)
open BatchModel (Raw)
open PCMKernelClosure
open PCMRecordFields (nth nth_rep nth_encode)
open PCMRecordCompose (packFields packFields_rep)
open PCMTraceDims (addWord addWord_rep unaryOf)
open PCMEnum (Routine routineAt encodeRoutine)
open ATG.PaperII.PaidClock2470 (ctxState)
open CanonicalClockNative (U)
noncomputable section
set_option maxHeartbeats 800000

def callFrame (k:Nat)(w:Raw):Raw:=packFields [descriptorField k,nth 0,id] w
theorem callFrame_rep (k:Nat):WRep (callFrame k):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact descriptorField_rep k
  · exact nth_rep 0
  · exact PCMIdentity.identity_rep

def clockBase (w:Raw):Raw:=addWord (nth 0) (fun _=>[true]) w
theorem clockBase_rep:WRep clockBase:=addWord_rep _ _ (nth_rep _) (ProducerBasic.const_rep _)

def degreeField (k:Nat)(w:Raw):Raw:=nth 1 (descriptorField k w)
theorem degreeField_rep (k:Nat):WRep (degreeField k):=
  PCMWordCompFull.wordComp (nth 1) (descriptorField k) (nth_rep 1) (descriptorField_rep k)

def clockDegree (k:Nat)(w:Raw):Raw:=addWord (degreeField k) (fun _=>[true]) w
theorem clockDegree_rep (k:Nat):WRep (clockDegree k):=
  addWord_rep _ _ (degreeField_rep k) (ProducerBasic.const_rep _)

def clockInput (k:Nat)(w:Raw):Raw:=packFields [clockBase,fun _=>[],clockDegree k,callFrame k] w
theorem clockInput_rep (k:Nat):WRep (clockInput k):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact clockBase_rep
  · exact ProducerBasic.const_rep []
  · exact clockDegree_rep k
  · exact callFrame_rep k

theorem clockBase_exact (m:Nat)(F:Raw)(ij:Nat×Nat)(ps:List (Nat×Nat)):
    clockBase (statePayload m F (ij::ps))=U (m+2):=by
  obtain ⟨h0,_,_,_⟩:=frame_fields_exact m F ij ps
  rw [clockBase,addWord,unaryOf,h0]
  simp [sourceSeed,PaperI.Native.mark,unaryOf,U,List.replicate_succ']

theorem clockInput_exact (m:Nat)(F:Raw)(ij:Nat×Nat)(ps:List (Nat×Nat))(k:Fin 2):
    clockInput k.val (statePayload m F (ij::ps))=
      let q:=routineAt (if k.val=0 then ij.1 else ij.2)
      ctxState (m+2) 0 q.degree
        (ConePack.encode [encodeRoutine q,sourceSeed m,statePayload m F (ij::ps)]) :=by
  obtain ⟨h0,_,_,_⟩:=frame_fields_exact m F ij ps
  obtain ⟨hd0,hd1⟩:=descriptor_fields_exact m F ij ps
  let q:=routineAt (if k.val=0 then ij.1 else ij.2)
  have hd:descriptorField k.val (statePayload m F (ij::ps))=encodeRoutine q:=by
    fin_cases k
    · exact hd0
    · exact hd1
  have hdegree:degreeField k.val (statePayload m F (ij::ps))=q.degreeWord:=by
    rw [degreeField,hd,encodeRoutine,nth_encode]
    · rfl
    · simp
  have hclock:clockDegree k.val (statePayload m F (ij::ps))=U q.degree:=by
    rw [clockDegree,addWord,unaryOf,hdegree]
    simp [U,Routine.degree,unaryOf,List.replicate_succ']
  change clockInput k.val (statePayload m F (ij::ps))=
      ctxState (m+2) 0 q.degree (ConePack.encode [encodeRoutine q,sourceSeed m,statePayload m F (ij::ps)])
  unfold clockInput callFrame packFields ctxState
  simp only [List.map_cons,List.map_nil,clockBase_exact,hclock,hd,h0,id_eq]
  rfl

#print axioms clockInput_rep
#print axioms clockInput_exact
end
end ATG.PaperII.BatchState2465
