import PaperIIPCMRowsInputCore
import PaperIIPCMRankTable
import PaperIIPCMGlobalTraceCore
/-! Actual complete global trace context generated from the three fields
of physical input [marked E, marked F, encoded certificate]. Expected
rank rows and original machine code table are generated natively from
the same extracted source code and run dimensions, not supplied oracles. -/
set_option maxHeartbeats 500000
namespace ATG.PaperII.PCMRowsInput
open PaperI.Native PCMKernelClosure PCMRecordCompose ConePack PCMTraceDims
open PCMRowsInput

def ranksField (w:Word):Word:=PCMRankTable.expectedRanks (dataOf w)
def tableField (k:Kind) (w:Word):Word:=PCMCodeTable.rows k (codeField w)
def ctxOf (k:Kind):Word→Word:=packFields [qField,rawField,timeUnary,traceField,ranksField,tableField k]

theorem ranksField_rep:WRep ranksField:=
  PCMWordCompFull.wordComp PCMRankTable.expectedRanks dataOf PCMRankTable.expectedRanks_rep dataOf_rep

theorem tableField_rep (k:Kind):WRep (tableField k):=
  PCMWordCompFull.wordComp (PCMCodeTable.rows k) codeField (PCMCodeTable.rows_rep k) codeField_rep

theorem ctxOf_rep (k:Kind):WRep (ctxOf k):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact qField_rep
  · exact rawField_rep
  · exact timeUnary_rep
  · exact traceField_rep
  · exact ranksField_rep
  · exact tableField_rep k

theorem ctxOf_exact (k:Kind) (E F:Word) (c:PCMNativeCert.Cert) (C:Code) (raw:Word)
    (he:parseMarked k E=some C) (hf:unmark F=some raw):
    ctxOf k (input E F c)=PCMGlobalTrace.ctx C.q raw (PCMNativeCert.tau c) c.trace
      (encode (rankRows C.q)) (encode (C.rows.map (PCMRecordCanonical.codeRecord C.q))) :=by
  let w:=input E F c
  obtain ⟨h0,hr,ht,hu,hz,hq⟩:=fields_exact k E F c C raw he hf
  have hdata:=dataOf_exact k E F c C raw he hf
  have hR:ranksField w=encode (rankRows C.q):=by
    unfold ranksField
    change PCMRankTable.expectedRanks (dataOf (input E F c))=_
    rw [hdata]
    exact PCMRankTable.expectedRanks_exact C.q raw (PCMNativeCert.tau c) c.trace 0
  have hT:tableField k w=encode (C.rows.map (PCMRecordCanonical.codeRecord C.q)):=by
    unfold tableField
    rw [show codeField w=E from h0]
    exact PCMCodeTable.rows_exact k E C he
  change ctxOf k w=_
  unfold ctxOf packFields PCMGlobalTrace.ctx
  simp only [List.map_cons,List.map_nil,show qField w=List.replicate C.q true from hq,
    show rawField w=raw from hr,show timeUnary w=List.replicate (PCMNativeCert.tau c) true from hu,
    show traceField w=c.trace from hz,hR,hT]
#print axioms ranksField_rep
#print axioms tableField_rep
#print axioms ctxOf_rep
#print axioms ctxOf_exact
end ATG.PaperII.PCMRowsInput
