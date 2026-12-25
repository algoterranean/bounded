import PaperIIPCMCertificateNativeFacts
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMCertificateNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordLocal ConePack
open PCMRecordHeadStep PCMTraceDims PCMConditionalWord PCMTraceFinalOutput
open PCMTraceFirstState PCMTraceStateAt PCMCodeShape PCMEnum PCMNativeCert PCMClocked PCMNumericTrace
open PCMConflictVerifier

/-- Exact original clocked positive decision on the canonical routine,
input and supplied trace record; bad program/physical input and timeout
use the same original default as decisionCert. -/
theorem decisionGate_exact (rows:Kind→Word→Bool) (hr:RowsExact rows) (H:DataExact)
    (r:Routine) (F:Word) (c:Cert):
    decisionGate rows (encode [encodeRoutine r,F,PCMCheckerWord.encodeCert c])=
    (decisionCert r F c==some true):=by
  unfold decisionGate decisionCert
  rw [fromRoutine_exact,checkedRoutine_exact rows hr,inputOK_exact]
  cases he:parseMarked .decision r.code <;> cases hf:unmark F
  all_goals simp [he,hf]
  cases hc:exactClock F r.degree c
  · simp [fullLast,hc]
  · cases hh:checkedRows .decision r.code F c with
    | none=>simp [fullLast,hc,hh,Bind.bind,Option.bind]
    | some p=>
      obtain ⟨C,cs⟩:=p
      simp [fullLast,hc,hh,Bind.bind,Option.bind,finalAccept_exact H hh]

/-- Exact original search certificate optional output, including malformed
code/input (some []), timeout/NO (some []), and a rejected genuine
certificate (none). -/
theorem searchGate_exact (rows:Kind→Word→Bool) (hr:RowsExact rows) (H:DataExact)
    (r:Routine) (F:Word) (c:Cert):
    searchGate rows (encode [encodeRoutine r,F,PCMCheckerWord.encodeCert c])=
    optionalOutput (searchCert r F c):=by
  unfold searchGate searchCert
  rw [fromRoutine_exact,checkedRoutine_exact rows hr,inputOK_exact]
  cases he:parseMarked .search r.code <;> cases hf:unmark F
  all_goals simp [he,hf,successRecord,optionalOutput]
  cases hc:exactClock F r.degree c
  · simp [fullLast,hc,noneRecord,optionalOutput]
  · cases hh:checkedRows .search r.code F c with
    | none=>simp [fullLast,hc,hh,Bind.bind,Option.bind,noneRecord,optionalOutput]
    | some p=>
      obtain ⟨C,cs⟩:=p
      simp [fullLast,hc,hh,Bind.bind,Option.bind,optionalOutput,successRecord,searchOutput,
        fromRoutine_exact,finalAccept_exact H hh,outputWord_exact H hh]

def certificateKernels (rows:Kind→Word→Bool)(h:∀ k,BRep (rows k))
    (hr:RowsExact rows)(H:DataExact):CertificateKernels where
  decisionGate:=decisionGate rows
  searchGate:=searchGate rows
  decision_rep:=decisionGate_rep rows h
  search_rep:=searchGate_rep rows h
  decision_exact:=decisionGate_exact rows hr H
  search_exact:=searchGate_exact rows hr H

#print axioms decisionGate_exact
#print axioms searchGate_exact
#print axioms certificateKernels
end ATG.PaperII.PCMCertificateNative
