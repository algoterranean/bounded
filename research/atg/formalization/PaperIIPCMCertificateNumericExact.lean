import PaperIIPCMCertificateNativeFacts
import PaperIIPCMNumericCandidate
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMCertificateNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordLocal ConePack
open PCMRecordHeadStep PCMTraceDims PCMConditionalWord PCMTraceFinalOutput
open PCMTraceFirstState PCMTraceStateAt PCMCodeShape PCMEnum PCMNativeCert PCMClocked PCMNumericTrace
open PCMConflictVerifier

theorem numericGate_exact (rows:Kind→Word→Bool) (hr:RowsExact rows) (H:DataExact)
    (E F:Word) (c:Cert):
    numericGate rows (rawInput E F c)=optionalOutput (firstAccept E F c):=by
  obtain ⟨_,_,ht⟩:=raw_field_exact E F c
  unfold numericGate firstAccept
  rw [hr,ht,PCMCertFront1057.unaryOK_exact]
  cases hh:checkedRows .search E F c
  · simp [hh,Bind.bind,Option.bind,noneRecord,optionalOutput]
  · rename_i p
    obtain ⟨C,cs⟩:=p
    rw [firstAcceptBool_exact H hh,outputWord_exact H hh]
    simp [hh,Bind.bind,Option.bind,optionalOutput,successRecord,noneRecord,Bool.and_assoc]
    split <;> rfl

/-- Assemble the exact native first-accept kernel from the actual full
row validator; no polynomial clock or numeric oracle is required. -/
def nativeFirstAcceptKernel (rows:Kind→Word→Bool) (hrep:∀ k,BRep (rows k)) (hr:RowsExact rows) (H:DataExact):
    PCMNumericCandidate.FirstAcceptKernel where
  gate:=numericGate rows
  rep:=numericGate_rep rows hrep
  exact_gate:=numericGate_exact rows hr H

#print axioms nativeFirstAcceptKernel
#print axioms numericGate_exact
end ATG.PaperII.PCMCertificateNative
