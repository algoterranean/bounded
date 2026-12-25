import PaperIIPCMRowsInput
import PaperIIPCMGlobalTraceNative
import PaperIIPCMCheckedRowsExact
import PaperIIPCMCertificateNativeCore
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMCheckedRowsNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMNativeCert
open PCMRecordHeadStep PCMTraceDims PCMRankTable PCMGlobalTrace PCMCheckedRowsExact
open PCMCertificateNative PCMTraceFinalOutput

/-- Complete actual native checker for original checkedRows.isSome.
Checks original legal code and physical input mark, the exact packed
geometry, independently generated rank table, and actual chronology. -/
def rowsGate (k:Kind) (w:Word):Bool:=
  inputOK k w &&
  traceShape k (PCMRowsInput.dataOf w) &&
  rankCheck (PCMRowsInput.dataOf w) &&
  nativeCheck k (PCMRowsInput.ctxOf k w)

theorem rowsGate_rep (k:Kind):BRep (rowsGate k):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _ (inputOK_rep k)
        (PCMBooleanComp.boolComp (traceShape k) PCMRowsInput.dataOf (traceShape_rep k) PCMRowsInput.dataOf_rep))
      (PCMBooleanComp.boolComp rankCheck PCMRowsInput.dataOf rankCheck_rep PCMRowsInput.dataOf_rep))
    (PCMBooleanComp.boolComp (nativeCheck k) (PCMRowsInput.ctxOf k) (nativeCheck_rep k) (PCMRowsInput.ctxOf_rep k))

theorem rowsGate_exact (k:Kind) (E F:Word) (c:Cert):
    rowsGate k (rawInput E F c)=(checkedRows k E F c).isSome :=by
  have h0:nth 0 (rawInput E F c)=E:=nth_encode _ _ (by simp)
  have h1:nth 1 (rawInput E F c)=F:=nth_encode _ _ (by simp)
  have hi:inputOK k (rawInput E F c)=((parseMarked k E).isSome && (unmark F).isSome):=by
    unfold inputOK
    rw [h0,h1,PCMCodeCap.parseFlag_eq]
    have hm:markOK F=(unmark F).isSome:=Bool.eq_iff_iff.mpr (PCMTraceFinalOutput.markOK_exact F)
    rw [hm]
  unfold rowsGate
  rw [hi]
  cases he:parseMarked k E with
  | none=>simp [checkedRows_bad_code _ _ _ _ he,he]
  | some C=>
    cases hf:unmark F with
    | none=>simp [checkedRows_bad_mark _ _ _ _ hf,he,hf]
    | some raw=>
      have hd:PCMRowsInput.dataOf (rawInput E F c)=data C.q raw (tau c) c.trace 0:=
        PCMRowsInput.dataOf_exact k E F c C raw he hf
      have hctx:PCMRowsInput.ctxOf k (rawInput E F c)=
        ctx C.q raw (tau c) c.trace (ConePack.encode (rankRows C.q))
          (ConePack.encode (C.rows.map (PCMRecordCanonical.codeRecord C.q))):=
        PCMRowsInput.ctxOf_exact k E F c C raw he hf
      rw [hd,hctx]
      apply Bool.eq_iff_iff.mpr
      simp only [he,hf,Option.isSome_some,Bool.true_and,Bool.and_eq_true]
      rw [packed_shape]
      cases hu:unpackTrace k C.q raw.length (tau c) c.trace with
      | none=>simp [checkedRows_bad_trace _ _ _ _ _ _ he hf hu,hu]
      | some p=>
        obtain ⟨R,W⟩:=p
        rw [rankCheck_exact k C.q raw (tau c) 0 c.trace R W hu,
          nativeCheck_decoded k E raw c.trace C (tau c) R W he hu,
          checkedRows_some_data_iff k E F c C raw R W he hf hu]
        simp [hu]

#print axioms rowsGate_rep
#print axioms rowsGate_exact
end ATG.PaperII.PCMCheckedRowsNative
