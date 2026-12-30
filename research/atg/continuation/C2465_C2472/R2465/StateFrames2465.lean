import Schedule2465
import PaperIISourceNativeBounded
import PaperIIPCMDescriptor
namespace ATG.PaperII.BatchState2465
open BatchPhysical2451 (schedule pairWord statePayload)
open BatchRuntime2443 (sourceSeed)
open BatchPrefixRuntime (full)
open BatchModel (Raw)
open PaperI.Native (mark unmark_mark)
open PCMKernelClosure
open PCMRecordFields (nth nth_rep nth_encode tail tail_rep tail_pairEncode)
open PCMRecordCompose (packFields packFields_rep)
open SourceNativeBounded (bitAt bitAt_rep bitAt_exact boundedLeast boundedLeast_rep boundedMask_exact)
open PCMRecordSlices (dropBy dropBy_rep dropBy_exact)
open PCMEnum (Routine routineAt encodeRoutine)
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def falseAt (w:Raw):Bool:= !bitAt w
theorem falseAt_rep:BRep falseAt:=PCMBooleanClosure.complement _ bitAt_rep

def seedBody (w:Raw):Raw:=boundedLeast falseAt id id w
theorem seedBody_rep:WRep seedBody:=boundedLeast_rep _ _ _ falseAt_rep PCMIdentity.identity_rep PCMIdentity.identity_rep

theorem seedBody_exact (m:Nat)(F:Raw):seedBody (full (List.replicate m true) F)=List.replicate m true:=by
  unfold seedBody SourceNativeBounded.boundedLeast
  rw [boundedMask_exact]
  let w:=full (List.replicate m true) F
  have he:(List.range w.length).map
      (fun i=>falseAt (pairRaw (List.replicate i true) w))=w.map (!·):=by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range,falseAt,bitAt_exact]
      have hi':i<w.length:=by simpa using hi
      rw [List.getElem?_eq_getElem hi']
      rfl
  change List.replicate (((List.range w.length).map
    (fun i=>falseAt (pairRaw (List.replicate i true) w))).findIdx id) true=_
  rw [he]
  have hf : (w.map (!·)).findIdx id=m := by
    unfold w full
    have hno:(List.replicate m false).findIdx id=m:=by
      have hx: (List.replicate m false).findIdx id=(List.replicate m false).length := (List.findIdx_eq_length (p:=id) (xs:=List.replicate m false)).mpr (fun x hx=>by
        have h : m≠0 ∧ x=false := by simpa using hx
        exact h.2)
      simpa using hx
    simp [List.map_append,List.map_replicate,List.findIdx_append,hno,List.findIdx_cons]
  rw [hf]

def skipSeed (w:Raw):Raw:=seedBody w++[true]
theorem skipSeed_rep:WRep skipSeed:=ProducerClockFields.append_rep _ _ seedBody_rep (ProducerBasic.const_rep [true])

def formulaBody (w:Raw):Raw:=dropBy skipSeed id w
theorem formulaBody_rep:WRep formulaBody:=dropBy_rep _ _ skipSeed_rep PCMIdentity.identity_rep

theorem formulaBody_exact (m:Nat)(F:Raw):formulaBody (full (List.replicate m true) F)=F:=by
  unfold formulaBody
  rw [dropBy_exact]
  · rw [skipSeed,seedBody_exact]
    simp [full,List.drop_append]
  · rw [skipSeed,seedBody_exact]
    simp [full]

def seedField (w:Raw):Raw:=mark (seedBody w)
theorem seedField_rep:WRep seedField:=PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep seedBody_rep

def scheduleField (w:Raw):Raw:=scheduleWord (seedBody w)
theorem scheduleField_rep:WRep scheduleField:=PCMWordCompFull.wordComp scheduleWord seedBody scheduleWord_rep seedBody_rep

def initialFrame (w:Raw):Raw:=packFields [seedField,formulaBody,scheduleField] w
theorem initialFrame_rep:WRep initialFrame:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact seedField_rep
  · exact formulaBody_rep
  · exact scheduleField_rep

theorem initialFrame_exact (m:Nat)(F:Raw):
    initialFrame (full (List.replicate m true) F)=statePayload m F (schedule m):=by
  simp [initialFrame,packFields,seedField,scheduleField,formulaBody_exact,seedBody_exact,scheduleWord_exact,statePayload,sourceSeed]

def stagePair (w:Raw):Raw:=nth 0 (nth 2 w)
theorem stagePair_rep:WRep stagePair:=PCMWordCompFull.wordComp (nth 0) (nth 2) (nth_rep _) (nth_rep _)

def remaining (w:Raw):Raw:=tail (nth 2 w)
theorem remaining_rep:WRep remaining:=PCMWordCompFull.wordComp tail (nth 2) tail_rep (nth_rep _)

def nextFrame (w:Raw):Raw:=packFields [nth 0,nth 1,remaining] w
theorem nextFrame_rep:WRep nextFrame:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact nth_rep 0
  · exact nth_rep 1
  · exact remaining_rep

theorem frame_fields_exact (m:Nat)(F:Raw)(ij:Nat×Nat)(ps:List (Nat×Nat)):
    nth 0 (statePayload m F (ij::ps))=sourceSeed m ∧
    nth 1 (statePayload m F (ij::ps))=F ∧
    stagePair (statePayload m F (ij::ps))=pairWord ij ∧
    remaining (statePayload m F (ij::ps))=ConePack.encode (ps.map pairWord):=by
  unfold statePayload stagePair remaining
  simp only [List.map_cons]
  have h0:nth 0 (ConePack.encode [sourceSeed m,F,ConePack.encode (pairWord ij::ps.map pairWord)])=sourceSeed m:=by
    rw [nth_encode];rfl;simp
  have h1:nth 1 (ConePack.encode [sourceSeed m,F,ConePack.encode (pairWord ij::ps.map pairWord)])=F:=by
    rw [nth_encode];rfl;simp
  have h2:nth 2 (ConePack.encode [sourceSeed m,F,ConePack.encode (pairWord ij::ps.map pairWord)])=
      ConePack.encode (pairWord ij::ps.map pairWord):=by rw [nth_encode];rfl;simp
  rw [h0,h1,h2]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [nth_encode];rfl;simp
  · exact tail_pairEncode _ _

theorem nextFrame_exact (m:Nat)(F:Raw)(ij:Nat×Nat)(ps:List (Nat×Nat)):
    nextFrame (statePayload m F (ij::ps))=statePayload m F ps:=by
  obtain ⟨h0,h1,_,ht⟩:=frame_fields_exact m F ij ps
  unfold nextFrame packFields
  simp only [List.map_cons,List.map_nil,h0,h1,ht]
  rfl

def descriptorField (k:Nat)(w:Raw):Raw:=
  PCMDescriptor.routineOf (strip (nth k (stagePair w)))
theorem descriptorField_rep (k:Nat):WRep (descriptorField k):=
  PCMWordCompFull.wordComp PCMDescriptor.routineOf _ PCMDescriptor.routineOf_rep
    (PCMWordCompFull.wordComp strip _ PCMStrip.strip_rep
      (PCMWordCompFull.wordComp (nth k) stagePair (nth_rep _) stagePair_rep))

theorem descriptor_fields_exact (m:Nat)(F:Raw)(ij:Nat×Nat)(ps:List (Nat×Nat)):
    descriptorField 0 (statePayload m F (ij::ps))=encodeRoutine (routineAt ij.1) ∧
    descriptorField 1 (statePayload m F (ij::ps))=encodeRoutine (routineAt ij.2):=by
  obtain ⟨_,_,hp,_⟩:=frame_fields_exact m F ij ps
  unfold descriptorField
  rw [hp]
  unfold pairWord
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  simp [sourceSeed,strip,unmark_mark,PCMDescriptor.routineOf_exact]

#print axioms seedBody_rep
#print axioms seedBody_exact
#print axioms initialFrame_rep
#print axioms initialFrame_exact
#print axioms nextFrame_rep
#print axioms nextFrame_exact
#print axioms frame_fields_exact
#print axioms descriptorField_rep
#print axioms descriptor_fields_exact
end
end ATG.PaperII.BatchState2465
