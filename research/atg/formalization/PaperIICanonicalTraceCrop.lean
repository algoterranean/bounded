import PaperIICanonicalTimeExact
import PaperIIPCMFlattenFull
import PaperIIPCMWireFieldsExact
/-! Native crop of a real bounded chronological trace from the larger
simulation horizon to its first terminal. This is the actual serializer:
each physical field is cropped at its own width, then rows are emitted
through the parameter table and the genuine streaming flattening routine.
It does not invent missing rows or materialize an unbounded run. -/
set_option maxHeartbeats 250000
namespace ATG.PaperII.CanonicalTraceCrop
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordSlices
open PCMTraceDims PCMTraceFirstState PCMTraceDims PCMTraceStateAt
open PCMWireFields PCMWordCompFull PCMParamFinishCore

/-- Input is ((original trace data, unary first terminal), unary row). -/
def baseData (w:Word):Word :=probeInput (pairRaw (left (left w)) (right w))
theorem baseData_rep:WRep baseData:=by
  have hL:=wordComp left left PCMLeft.left_rep PCMLeft.left_rep
  exact wordComp probeInput (fun w=>pairRaw (left (left w)) (right w)) probeInput_rep (PCMPairFull.pair _ _ hL PCMRight.right_rep)

def cropTime (w:Word):Word :=right (left w)
theorem cropTime_rep:WRep cropTime:=wordComp right left PCMRight.right_rep PCMLeft.left_rep

def shortWidth (w:Word):Word:=cropTime w++[true]
theorem shortWidth_rep:WRep shortWidth:=ProducerClockFields.append_rep _ _ cropTime_rep (ProducerBasic.const_rep _)
def longWidth (w:Word):Word:=mulWord (fun _=>[true,true]) shortWidth w
theorem longWidth_rep:WRep longWidth:=mulWord_rep _ _ (ProducerBasic.const_rep _) shortWidth_rep

def sourcePart (j:Nat):Word→Word:=fun w=>wirePart .decision j (baseData w)
theorem sourcePart_rep (j:Nat):WRep (sourcePart j):=
  wordComp (wirePart .decision j) baseData (wirePart_rep _ _) baseData_rep

def cropPart (j:Nat):Word→Word:=
  if j<2 then sourcePart j
  else if j<7 then takeBy shortWidth (sourcePart j)
  else takeBy longWidth (sourcePart j)

theorem cropPart_rep (j:Nat):WRep (cropPart j):=by
  unfold cropPart
  split
  · exact sourcePart_rep _
  · split
    · exact takeBy_rep _ _ shortWidth_rep (sourcePart_rep _)
    · exact takeBy_rep _ _ longWidth_rep (sourcePart_rep _)

def row (w:Word):Word:=PCMFlattenFull.flatten (packFields ((List.range 12).map cropPart) w)
theorem row_rep:WRep row:=by
  apply wordComp PCMFlattenFull.flatten _ PCMFlattenFull.flatten_rep
  apply packFields_rep
  intro f hf
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hf
  exact cropPart_rep j

def cropInput (w:Word):Word:=
  pairRaw (pairRaw w (CanonicalTimeNative.timeWord .decision w)) (CanonicalTimeNative.timeWord .decision w)
theorem cropInput_rep:WRep cropInput:=by
  have h:=CanonicalTimeNative.timeWord_rep .decision
  exact PCMPairFull.pair _ _ (PCMPairFull.pair _ _ PCMIdentity.identity_rep h) h

def rowStream (w:Word):Word:=PCMFlattenFull.flatten (paramTable row (cropInput w))
theorem rowStream_rep:WRep rowStream:=
  wordComp PCMFlattenFull.flatten (fun w=>paramTable row (cropInput w)) PCMFlattenFull.flatten_rep
    (wordComp (paramTable row) cropInput (PCMParamTable.table row row_rep) cropInput_rep)

def crop (w:Word):Word:=mark (rankRaw w++rowStream w)
theorem crop_rep:WRep crop:=
  wordComp mark (fun w=>rankRaw w++rowStream w) PCMMarker.marker_rep (ProducerClockFields.append_rep rankRaw rowStream rankRaw_rep rowStream_rep)

theorem baseData_exact (q:Nat) (F:Word) (B t i:Nat) (w:Word):
    baseData (pairRaw (pairRaw (data q F B w 0) (List.replicate t true)) (List.replicate i true))=
      data q F B w i :=by
  rw [baseData,left_pair,left_pair,right_pair]
  exact probe_exact q F B w 0 i

theorem cropInput_exact (A:Code) (F:Word) (B:Nat) (hA:Loader.Legal .decision A):
    let w:=data A.q F B (CanonicalRecords.traceWord A F B) 0
    let t:=CanonicalRecords.boundedTime A F B
    cropInput w=pairRaw (pairRaw w (List.replicate t true)) (List.replicate t true) :=by
  dsimp only
  rw [cropInput,CanonicalTimeNative.timeWord_exact A F B hA]

theorem rowStream_exact (A:Code) (F:Word) (B:Nat) (hA:Loader.Legal .decision A):
    let w:=data A.q F B (CanonicalRecords.traceWord A F B) 0
    let t:=CanonicalRecords.boundedTime A F B
    rowStream w=((List.range (t+1)).map (fun i=>row (pairRaw (pairRaw w (List.replicate t true))
      (List.replicate i true)))).flatten :=by
  dsimp only
  rw [rowStream,cropInput_exact A F B hA,paramTable,left_pair,right_pair,List.length_replicate,
    PCMFlattenFull.flatten_encoded]
  rfl

#print axioms baseData_rep
#print axioms cropPart_rep
#print axioms row_rep
#print axioms cropInput_rep
#print axioms rowStream_rep
#print axioms crop_rep
#print axioms baseData_exact
#print axioms cropInput_exact
#print axioms rowStream_exact
end ATG.PaperII.CanonicalTraceCrop
