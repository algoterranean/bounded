import TaggedFrames2465
import TaggedResult
import LegalOnly
namespace ATG.PaperII.BatchState2465
open BatchPhysical2451 (statePayload guardStage)
open BatchPhysical2471 (taggedContinue taggedAnswer)
open BatchRuntime2443 (sourceSeed rowEncode)
open BatchDynamic2468 (actual_dynamic_output stageData stageData_guardStage)
open BatchModel (Raw)
open PCMKernelClosure
open PCMRecordFields (nth nth_rep nth_encode)
open PCMRecordCompose (packFields packFields_rep)
open PCMRecordLocal (eqConst eqConst_rep)
open PCMEnum (Routine routineAt)
open PCMClocked (searchValue)
open PaperI.Native (mark)
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

def payloadSeed (w:Raw):Raw:=nth 0 (nth 0 w)
theorem payloadSeed_rep:WRep payloadSeed:=PCMWordCompFull.wordComp (nth 0) (nth 0) (nth_rep _) (nth_rep _)

def payloadFormula (w:Raw):Raw:=mark (nth 1 (nth 0 w))
theorem payloadFormula_rep:WRep payloadFormula:=
  PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep (PCMWordCompFull.wordComp (nth 1) (nth 0) (nth_rep _) (nth_rep _))

def stageInput (w:Raw):Raw:=packFields [payloadSeed,payloadFormula,nth 1,nth 2] w
theorem stageInput_rep:WRep stageInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact payloadSeed_rep
  · exact payloadFormula_rep
  · exact nth_rep 1
  · exact nth_rep 2

def postInput (m:Nat)(F:Raw)(ij:Nat×Nat)(ps:List (Nat×Nat))(G H:Raw):Raw:=
  ConePack.encode [statePayload m F (ij::ps),G,H]

theorem stageInput_exact (m:Nat)(F:Raw)(ij:Nat×Nat)(ps:List (Nat×Nat))(G H:Raw):
    stageInput (postInput m F ij ps G H)=ATG.PaperII.BatchDynamic2468.input m (mark F) G H:=by
  obtain ⟨h0,h1,_,_⟩:=frame_fields_exact m F ij ps
  have hA:nth 0 (postInput m F ij ps G H)=statePayload m F (ij::ps):=by rw [postInput,nth_encode];rfl;simp
  have hB:nth 1 (postInput m F ij ps G H)=G:=by rw [postInput,nth_encode];rfl;simp
  have hC:nth 2 (postInput m F ij ps G H)=H:=by rw [postInput,nth_encode];rfl;simp
  simp only [stageInput,packFields,List.map_cons,List.map_nil,payloadSeed,payloadFormula,hA,hB,hC,h0,h1]
  rfl

def resultFrame (w:Raw):Raw:=packFields [payloadSeed,payloadFormula,nth 1,nth 2,fun w=>nextFrame (nth 0 w)] w
theorem resultFrame_rep:WRep resultFrame:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact payloadSeed_rep
  · exact payloadFormula_rep
  · exact nth_rep 1
  · exact nth_rep 2
  · exact PCMWordCompFull.wordComp nextFrame (nth 0) nextFrame_rep (nth_rep 0)

theorem resultFrame_exact (m:Nat)(F:Raw)(ij:Nat×Nat)(ps:List (Nat×Nat))(G H:Raw):
    resultFrame (postInput m F ij ps G H)=
      ATG.PaperII.BatchDynamic2468.resultInput m (mark F) G H (statePayload m F ps):=by
  obtain ⟨h0,h1,_,_⟩:=frame_fields_exact m F ij ps
  have hA:nth 0 (postInput m F ij ps G H)=statePayload m F (ij::ps):=by rw [postInput,nth_encode];rfl;simp
  have hB:nth 1 (postInput m F ij ps G H)=G:=by rw [postInput,nth_encode];rfl;simp
  have hC:nth 2 (postInput m F ij ps G H)=H:=by rw [postInput,nth_encode];rfl;simp
  simp only [resultFrame,packFields,List.map_cons,List.map_nil,payloadSeed,payloadFormula,hA,hB,hC,h0,h1,nextFrame_exact]
  rfl

theorem actual_post (r:Routine):∃ f:Raw→Raw,WRep f ∧ ∀ m F ij ps,
    f (postInput m F ij ps
      (searchValue (routineAt ij.1) (sourceSeed m))
      (searchValue (routineAt ij.2) (sourceSeed m)))=
      match guardStage r m F ij with
      | none=>taggedContinue m F ps
      | some row=>taggedAnswer row.bit:=by
  obtain ⟨f,hf,he⟩:=BatchDynamic2468.actual_tagOutput r
  refine ⟨fun w=>f (resultFrame w),PCMWordCompFull.wordComp f resultFrame hf resultFrame_rep,?_⟩
  intro m F ij ps
  change f (resultFrame (postInput m F ij ps (searchValue (routineAt ij.1) (sourceSeed m)) (searchValue (routineAt ij.2) (sourceSeed m)))) = _
  rw [resultFrame_exact,he,stageData_guardStage]
  unfold guardStage
  rfl

def entryLegal (w:Raw):Bool:=NativePack2462.legal (mark (nth 1 (entryFrame w)))
theorem entryLegal_rep:BRep entryLegal:=
  PCMBooleanComp.boolComp NativePack2462.legal _ NativePack2462.legal_rep
    (PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep
      (PCMWordCompFull.wordComp (nth 1) entryFrame (nth_rep _) entryFrame_rep))

theorem entryLegal_exact (m:Nat)(F:Raw)(ps:List (Nat×Nat)):
    entryLegal (BatchPhysical2471.taggedEntry m F ps)=(RawParser.parse (mark F)).isSome:=by
  rw [entryLegal,entryFrame_exact,statePayload,nth_encode]
  · rfl
  · simp

def liveEntry (w:Raw):Bool:=entryLegal w && !taggedExhausted w
theorem liveEntry_rep:BRep liveEntry:=
  PCMConjunctionFull.conjunction _ _ entryLegal_rep (PCMBooleanClosure.complement _ taggedExhausted_rep)

theorem liveEntry_exact (m:Nat)(F:Raw)(ps:List (Nat×Nat)):
    liveEntry (BatchPhysical2471.taggedEntry m F ps)=((RawParser.parse (mark F)).isSome && !ps.isEmpty):=by
  rw [liveEntry,entryLegal_exact,taggedExhausted_exact]

#print axioms liveEntry_rep
#print axioms liveEntry_exact
#print axioms actual_post
#print axioms entryLegal_rep
#print axioms entryLegal_exact
end
end ATG.PaperII.BatchState2465
