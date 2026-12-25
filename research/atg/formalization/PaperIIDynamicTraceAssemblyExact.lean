import PaperIIDynamicTraceAssembly
/-! Actual physical full trace serialization from a represented native
configuration-at-index function. The input/query codec, all physical
rows, rank, flattening, and packed data are exact. -/
set_option maxHeartbeats 600000
namespace ATG.PaperII.DynamicTraceAssembly
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWireFields
open PCMTraceDims PCMWordCompFull PCMParamFinishCore ConePack
open CanonicalRecords
open CanonicalClockNative (U)
open FairProducer
open Loader (Legal markedCode serialize_exact makeChain_getD_at)

def atQuery (A:Code) (F:Word) (B i:Nat):Word:=encode [markedCode .decision A,F,U B,U i]
def actualRow (A:Code) (F:Word) (B i:Nat):Config:=
  iterate (step .decision (some A) F) (initial .decision (some A) B) i

theorem rowQuery_exact (A:Code) (F:Word) (B i:Nat):
    rowQuery (pairRaw (input A F B) (U i))=atQuery A F B i :=by
  unfold rowQuery packFields
  simp only [List.map_cons,List.map_nil,left_pair,right_pair]
  rw [show nth 0 (input A F B)=markedCode .decision A from nth_encode _ _ (by simp),
      show nth 1 (input A F B)=F from nth_encode _ _ (by simp),
      show nth 2 (input A F B)=U B from nth_encode _ _ (by simp)]
  rfl

def ActualRowAt (f:Word→Word):Prop:=
  ∀ A F B i,Legal .decision A→i≤B→
    f (atQuery A F B i)=encode (physicalFields (encodeWire .decision A.q F.length B (actualRow A F B i)))

theorem emittedRow_exact (f:Word→Word) (hf:ActualRowAt f) (A:Code) (F:Word) (B i:Nat)
    (hA:Legal .decision A) (hi:i≤B):
    emittedRow f (pairRaw (input A F B) (U i))=
      (wireCodec .decision A.q F.length B).encode
        (encodeWire .decision A.q F.length B (actualRow A F B i)) :=by
  rw [emittedRow,rowQuery_exact,hf A F B i hA hi,PCMFlattenFull.flatten_encoded]
  have hInv:=iterate_inv .decision A F B i (serialize_exact _ _ hA)
  have hg:(wireCodec .decision A.q F.length B).good
      (encodeWire .decision A.q F.length B (actualRow A F B i)):=encodeWire_packable hInv hi
  exact (physicalFields_flatten .decision A.q F.length B _ hg).symm

theorem records_at (A:Code) (F:Word) (B i:Nat) (hi:i≤B):
    (records A F B).getD i (initial .decision (some A) B)=actualRow A F B i :=by
  unfold records actualRow
  rw [makeChain_getD_at _ _ (initial .decision (some A) B) _ _ hi,←iterate_chain]

theorem rowStream_exact (f:Word→Word) (hf:ActualRowAt f) (A:Code) (F:Word) (B:Nat)
    (hA:Legal .decision A):
    rowStream f (input A F B)=
      (listCodec (wireCodec .decision A.q F.length B) (B+1)).encode
        ((records A F B).map (encodeWire .decision A.q F.length B)) :=by
  let w:=input A F B
  have hTb:tableInput w=pairRaw w (U B):=by rw [tableInput,show nth 2 w=U B from nth_encode _ _ (by simp)]
  have hlen:(records A F B).length=B+1:=by simp [records,makeChain_length]
  change rowStream f w=_
  rw [rowStream,hTb,paramTable,left_pair,right_pair,PCMFlattenFull.flatten_encoded]
  have hU:(U B).length=B:=by simp [U]
  rw [hU,PCMCodecTotal.list_concat _ _ _ (by simp [hlen])]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_map]
    have hi':i≤B:=by simp at hi;omega
    rw [show PCMTablesUnaryGrow.unary i=U i from rfl,emittedRow_exact f hf A F B i hA hi']
    have hidx:i<(records A F B).length:=by omega
    have h:=records_at A F B i hi'
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx] at h
    simp only [Option.getD_some] at h
    rw [h]

theorem trace_exact (f:Word→Word) (hf:ActualRowAt f) (A:Code) (F:Word) (B:Nat)
    (hA:Legal .decision A):
    trace f (input A F B)=traceWord A F B :=by
  rw [trace,rankStream_exact _ _ _ hA,rowStream_exact f hf _ _ _ hA]
  unfold traceWord packTrace packedCodec pairCodec
  apply congrArg mark
  have hR:(listCodec (bitsCodec (width A.q)) (A.q+2)).encode (rankRows A.q)=(rankRows A.q).flatten:=by
    rw [PCMCodecTotal.list_concat _ _ _ (by simp [rankRows])]
    simp [bitsCodec]
  change _=(listCodec (bitsCodec (width A.q)) (A.q+2)).encode (rankRows A.q) ++
    (listCodec (wireCodec .decision A.q F.length B) (B+1)).encode
      ((records A F B).map (encodeWire .decision A.q F.length B))
  rw [hR]

theorem full_exact (f:Word→Word) (hf:ActualRowAt f) (A:Code) (F:Word) (B:Nat)
    (hA:Legal .decision A):
    full f (input A F B)=data A.q F B (traceWord A F B) 0 :=by
  unfold full packFields
  simp only [List.map_cons,List.map_nil,qField_exact _ _ _ hA,trace_exact _ hf _ _ _ hA]
  rw [show nth 1 (input A F B)=F from nth_encode _ _ (by simp),
      show nth 2 (input A F B)=U B from nth_encode _ _ (by simp)]
  rfl

#print axioms rowQuery_exact
#print axioms emittedRow_exact
#print axioms records_at
#print axioms rowStream_exact
#print axioms trace_exact
#print axioms full_exact
end ATG.PaperII.DynamicTraceAssembly
