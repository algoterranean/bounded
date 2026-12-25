import PaperIICanonicalTraceCropExact
import PaperIICanonicalTimeHull
/-! Native full canonical packed trace name, conditional only on a
represented actual larger bounded simulation data word. This removes
both time-name and trace-name redundancy in the model closure ledger. -/
set_option maxHeartbeats 1500000
namespace ATG.PaperII.CanonicalTraceCrop
open PaperI.Native PCMKernelClosure PCMTraceDims PCMWireFields
open CanonicalRecords CanonicalBounded FairProducer
open Loader (Legal makeChain_getD_at)
open SourceNativeClosure SourceMarkerClosure SaturatedSourceHull

theorem crop_stream_exact (A:Code) (F:Word) (B:Nat) (hA:Legal .decision A):
    let w:=data A.q F B (traceWord A F B) 0
    let t:=boundedTime A F B
    rowStream w=(listCodec (wireCodec .decision A.q F.length t) (t+1)).encode
      ((records A F t).map (encodeWire .decision A.q F.length t)) :=by
  intro w t
  rw [rowStream_exact A F B hA]
  have ht:t≤B:=boundedTime_le A F B
  have hr:(records A F t).length=t+1:=by simp [records,makeChain_length]
  rw [PCMCodecTotal.list_concat _ _ _ (by simp [hr])]
  congr 1
  apply List.ext_getElem
  · simp [hr,t]
  · intro i hi hj
    have hi':i≤t:=by simp at hi;omega
    rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_map]
    have h:=crop_row_exact A F B t i hA hi' ht
    rw [h]
    have hc:=makeChain_getD_at (step .decision (some A) F) (initial .decision (some A) t)
      (initial .decision (some A) t) t i hi'
    rw [←iterate_chain] at hc
    have he:(records A F t)[i]=(iterate (step .decision (some A) F) (initial .decision (some A) t) i):=by
      simpa [records,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [makeChain_length];omega : i<(makeChain (step .decision (some A) F) (initial .decision (some A) t) t).length)] using hc
    rw [he]

theorem crop_exact (A:Code) (F:Word) (B:Nat) (hA:Legal .decision A):
    crop (data A.q F B (traceWord A F B) 0)=traceAt A F B :=by
  let t:=boundedTime A F B
  unfold crop traceAt traceWord
  rw [rank_raw_exact .decision A.q F B 0 _ _ (unpackTrace_exact.mp (CanonicalTimeNative.canonical_unpack A F B hA)).1]
  change mark ((rankRows A.q).flatten++rowStream (data A.q F B (CanonicalRecords.traceWord A F B) 0))=_
  rw [crop_stream_exact A F B hA]
  unfold packTrace packedCodec pairCodec
  congr 2
  rw [PCMCodecTotal.list_concat _ _ _ (by simp [rankRows])]
  simp [bitsCodec]

theorem trace_name_from_trace_data (P:Problem) (hg:Covers P.g) (i C D:Nat)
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

#print axioms crop_stream_exact
#print axioms crop_exact
#print axioms trace_name_from_trace_data
end ATG.PaperII.CanonicalTraceCrop
