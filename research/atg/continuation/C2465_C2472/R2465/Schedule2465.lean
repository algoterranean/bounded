import PhysicalTapeRepair
import NegativeRows2457
import PaperIIPCMSquareOrdinal1065
import PaperIIPCMTraceDimArithmetic
import PaperIIPCMPermitTableFull
namespace ATG.PaperII.BatchState2465
open BatchPhysical2451 (schedule pairWord)
open BatchRuntime2443 (sourceSeed)
open BatchPhysical2459 (Suffix)
open BatchModel (Raw)
open PaperI.Native (mark)
open PCMKernelClosure
open PCMRecordFields (nth nth_rep nth_encode)
open PCMRecordCompose (packFields packFields_rep)
open PCMNativeUnpair1065 (less less_rep less_exact)
open PCMSquareOrdinal1065 (entry entry_native square_get)
open PCMNativeUnpair1065 (U encoded)
open PCMPermitTableAlgebra (tableOf tableOf_rep tableOf_exact)
open PCMTraceDims (mulWord mulWord_rep unaryOf)
open FixedPack2457 (frame frame_exact encode_frames)
open FiniteFairIndices (square_length)
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def markedNth (j:Nat)(w:Raw):Raw:=mark (nth j w)
theorem markedNth_rep (j:Nat):WRep (markedNth j):=
  PCMWordCompFull.wordComp mark (nth j) PCMMarker.marker_rep (nth_rep j)

def pairMarker (w:Raw):Raw:=packFields [markedNth 0,markedNth 1] w
theorem pairMarker_rep:WRep pairMarker:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl <;> apply markedNth_rep

theorem pairMarker_exact (a b:Nat):
    pairMarker (encoded a b)=pairWord (a,b):=by
  unfold pairMarker packFields markedNth pairWord encoded sourceSeed
  have h0:nth 0 (ConePack.encode [U a,U b])=U a:=nth_encode _ _ (by simp)
  have h1:nth 1 (ConePack.encode [U a,U b])=U b:=nth_encode _ _ (by simp)
  simp [h0,h1,U]

def ordinalPair (w:Raw):Raw:=pairMarker (encoded (entry w.length).1 (entry w.length).2)
theorem ordinalPair_rep:WRep ordinalPair:=
  PCMWordCompFull.wordComp pairMarker _ pairMarker_rep entry_native

theorem ordinalPair_exact (i:Nat):ordinalPair (List.replicate i true)=pairWord (entry i):=by
  unfold ordinalPair
  rw [List.length_replicate,pairMarker_exact]

def frameWord (w:Raw):Raw:=frame w
theorem frameWord_rep:WRep frameWord:=by
  have h:WRep (packFields [id]):=by
    apply packFields_rep
    intro f hf
    have he:f=id:=by simpa using hf
    rw [he]
    exact PCMIdentity.identity_rep
  exact PCMWordCompFull.wordComp strip _ PCMStrip.strip_rep
    (PCMWordCompFull.wordComp strip _ PCMStrip.strip_rep h)

def cap (w:Raw):Raw:=mulWord id id w
theorem cap_rep:WRep cap:=mulWord_rep _ _ PCMIdentity.identity_rep PCMIdentity.identity_rep

def ordinalFrame (w:Raw):Raw:=frameWord (ordinalPair (left w))
theorem ordinalFrame_rep:WRep ordinalFrame:=
  PCMWordCompFull.wordComp frameWord _ frameWord_rep
    (PCMWordCompFull.wordComp ordinalPair left ordinalPair_rep PCMLeft.left_rep)

def boundedFrame (w:Raw):Raw:=if less left right w then ordinalFrame w else []
theorem boundedFrame_rep:WRep boundedFrame:=
  PCMConditionalWord.gate_rep _ _ (less_rep _ _ PCMLeft.left_rep PCMRight.right_rep) ordinalFrame_rep

def scheduleStream (w:Raw):Raw:=PCMFlattenFull.flatten (tableOf boundedFrame cap cap w)
theorem scheduleStream_rep:WRep scheduleStream:=
  PCMWordCompFull.wordComp PCMFlattenFull.flatten _ PCMFlattenFull.flatten_rep
    (tableOf_rep PCMPermitTableFull.table _ _ _ boundedFrame_rep cap_rep cap_rep)

def scheduleWord (w:Raw):Raw:=mark (scheduleStream w++cap w)
theorem scheduleWord_rep:WRep scheduleWord:=
  PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep (ProducerClockFields.append_rep _ _ scheduleStream_rep cap_rep)

theorem cap_exact (m:Nat):cap (List.replicate m true)=List.replicate (m*m) true:=by
  unfold cap mulWord unaryOf PCMUnaryProduct.unaryProduct
  rw [(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]
  simp

theorem boundedFrame_exact (i n:Nat):
    boundedFrame (pairRaw (List.replicate i true) (List.replicate n true))=
      if i<n then frame (pairWord (entry i)) else []:=by
  have h:less left right (pairRaw (List.replicate i true) (List.replicate n true))=true ↔ i<n:=by
    rw [less_exact,left_pair,right_pair];simp
  unfold boundedFrame ordinalFrame frameWord
  rw [left_pair,ordinalPair_exact]
  by_cases hh:i<n
  · simp [h.mpr hh,hh]
  · simp [show less left right (pairRaw (List.replicate i true) (List.replicate n true))=false by
      cases he:less left right (pairRaw (List.replicate i true) (List.replicate n true))
      · rfl
      · exact False.elim (hh (h.mp he)),hh]

theorem scheduleStream_exact (m:Nat):
    scheduleStream (List.replicate m true)=((schedule m).map (fun p=>frame (pairWord p))).flatten:=by
  rw [scheduleStream,tableOf_exact,PCMFlattenFull.flatten_encoded,cap_exact,List.length_replicate,List.range_succ,List.map_append,List.flatten_append]
  simp only [List.map_cons,List.map_nil,boundedFrame_exact,Nat.lt_irrefl,if_false,List.nil_append,List.append_nil,List.flatten_nil]
  have he:(List.range (m*m)).map (fun i=>if i<m*m then frame (pairWord (entry i)) else [])=
      (schedule m).map (fun p=>frame (pairWord p)):=by
    apply List.ext_getElem
    · simp [schedule,square_length]
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range]
      have h:i<m*m:=by simpa using hi
      rw [if_pos h]
      have hh:=square_get m i h
      have h' : i<(schedule m).length:=by simpa [schedule,square_length] using h
      change (schedule m)[i]?=some (entry i) at hh
      rw [List.getElem?_eq_getElem h'] at hh
      rw [Option.some.inj hh]
  rw [he]
  simp

theorem scheduleWord_exact (m:Nat):
    scheduleWord (List.replicate m true)=ConePack.encode ((schedule m).map pairWord):=by
  rw [scheduleWord,scheduleStream_exact,cap_exact,encode_frames]
  simp [schedule,square_length,List.map_map,Function.comp_def]

#print axioms scheduleWord_rep
#print axioms scheduleWord_exact
end
end ATG.PaperII.BatchState2465
