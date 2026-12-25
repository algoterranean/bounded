import PaperIIDynamicStepEmit
import PaperIIPCMRankTable
import PaperIICanonicalClockHull
/-! Actual variable-code chronological row-table and plain physical
trace serialization. Only a genuine bounded configuration-at-index
producer remains; rank prefix, row flattening, framing, and fullData
are native programs, not a polynomial-length assumption. -/
set_option maxHeartbeats 700000
namespace ATG.PaperII.DynamicTraceAssembly
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWireFields
open PCMTraceDims PCMWordCompFull PCMParamFinishCore ConePack
open CanonicalRecords
open CanonicalClockNative (U)
open FairProducer
open Loader (Legal markedCode serialize_exact)
noncomputable section

def input (A:Code) (F:Word) (B:Nat):Word:=encode [markedCode .decision A,F,U B]
def qField (w:Word):Word:=PCMCodeShape.qWord (nth 0 w)
theorem qField_rep:WRep qField:=wordComp PCMCodeShape.qWord (nth 0) PCMCodeShape.qWord_rep (nth_rep 0)
theorem qField_exact (A:Code) (F:Word) (B:Nat) (hA:Legal .decision A):qField (input A F B)=U A.q:=by
  unfold qField input
  rw [nth_encode _ _ (by simp)]
  have hp:=serialize_exact .decision A hA
  obtain ⟨D,hE,hq,hD,_,_⟩:=parseMarked_exact hp
  have hsc:0<scans .decision:=by decide
  have hrw:0<rowWidth .decision A.q:=by unfold rowWidth width;omega
  have hc:A.q≤D.length:=by rw [hD];exact (Nat.le_mul_of_pos_right _ hsc).trans (Nat.le_mul_of_pos_right _ hrw)
  rw [hE]
  simpa [U,List.append_assoc] using PCMCodeShape.qWord_literal A.q D hc

def rankData:Word→Word:=packFields [qField,nth 1,nth 2,fun _=>[],fun _=>[]]
theorem rankData_rep:WRep rankData:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact qField_rep
  · exact nth_rep 1
  · exact nth_rep 2
  · exact ProducerBasic.const_rep []
  · exact ProducerBasic.const_rep []
def rankStream (w:Word):Word:=PCMFlattenFull.flatten (PCMRankTable.expectedRanks (rankData w))
theorem rankStream_rep:WRep rankStream:=
  wordComp PCMFlattenFull.flatten _ PCMFlattenFull.flatten_rep (wordComp PCMRankTable.expectedRanks rankData PCMRankTable.expectedRanks_rep rankData_rep)

theorem rankStream_exact (A:Code) (F:Word) (B:Nat) (hA:Legal .decision A):
    rankStream (input A F B)=(rankRows A.q).flatten:=by
  have he:rankData (input A F B)=data A.q F B [] 0:=by
    unfold rankData packFields
    simp only [List.map_cons,List.map_nil,qField_exact _ _ _ hA]
    rw [show nth 1 (input A F B)=F from nth_encode _ _ (by simp),show nth 2 (input A F B)=U B from nth_encode _ _ (by simp)]
    rfl
  rw [rankStream,he,PCMRankTable.expectedRanks_exact,PCMFlattenFull.flatten_encoded]

def rowQuery (w:Word):Word:=packFields [fun w=>nth 0 (left w),fun w=>nth 1 (left w),fun w=>nth 2 (left w),right] w
theorem rowQuery_rep:WRep rowQuery:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact wordComp (nth 0) left (nth_rep 0) PCMLeft.left_rep
  · exact wordComp (nth 1) left (nth_rep 1) PCMLeft.left_rep
  · exact wordComp (nth 2) left (nth_rep 2) PCMLeft.left_rep
  · exact PCMRight.right_rep
def emittedRow (f:Word→Word) (w:Word):Word:=PCMFlattenFull.flatten (f (rowQuery w))
theorem emittedRow_rep (f:Word→Word) (hf:WRep f):WRep (emittedRow f):=
  wordComp PCMFlattenFull.flatten (fun w=>f (rowQuery w)) PCMFlattenFull.flatten_rep (wordComp f rowQuery hf rowQuery_rep)
def tableInput (w:Word):Word:=pairRaw w (nth 2 w)
theorem tableInput_rep:WRep tableInput:=PCMPairFull.pair _ _ PCMIdentity.identity_rep (nth_rep 2)
def rowStream (f:Word→Word) (w:Word):Word:=PCMFlattenFull.flatten (paramTable (emittedRow f) (tableInput w))
theorem rowStream_rep (f:Word→Word) (hf:WRep f):WRep (rowStream f):=
  wordComp PCMFlattenFull.flatten (fun w=>paramTable (emittedRow f) (tableInput w)) PCMFlattenFull.flatten_rep
    (wordComp (paramTable (emittedRow f)) tableInput (PCMParamTable.table _ (emittedRow_rep f hf)) tableInput_rep)
def trace (f:Word→Word) (w:Word):Word:=mark (rankStream w++rowStream f w)
theorem trace_rep (f:Word→Word) (hf:WRep f):WRep (trace f):=
  wordComp mark _ PCMMarker.marker_rep (ProducerClockFields.append_rep _ _ rankStream_rep (rowStream_rep f hf))

def full (f:Word→Word):Word→Word:=packFields [qField,nth 1,nth 2,trace f,fun _=>[]]
theorem full_rep (f:Word→Word) (hf:WRep f):WRep (full f):=by
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  · exact qField_rep
  · exact nth_rep 1
  · exact nth_rep 2
  · exact trace_rep f hf
  · exact ProducerBasic.const_rep []

#print axioms qField_exact
#print axioms rankStream_rep
#print axioms rankStream_exact
#print axioms full_rep
end
end ATG.PaperII.DynamicTraceAssembly
