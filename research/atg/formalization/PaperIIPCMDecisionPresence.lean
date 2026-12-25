import PaperIIPCMNativeComplete

/-! Exact genuine membership-certificate presence. The original
clocked decision relation returns some false for malformed code/input,
and none for an invalid supplied trace on otherwise valid code/input.
This native Boolean gate distinguishes the two cases, rather than
treating every failed positive gate as a valid NO result. -/
namespace ATG.PaperII.PCMDecisionPresence
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMCertificateNative PCMNativeCert PCMClocked PCMEnum ConePack PCMNativeComplete
set_option maxHeartbeats 600000

def validGate (rows:Kind→Word→Bool) (w:Word):Bool:=
  !(inputOK .decision (fromRoutine w)) || checkedRoutine rows .decision w

theorem validGate_rep (rows:Kind→Word→Bool)(h:∀ k,BRep (rows k)):BRep (validGate rows):=by
  have hI:BRep (fun w=>inputOK .decision (fromRoutine w)):=
    PCMBooleanComp.boolComp (inputOK .decision) fromRoutine (inputOK_rep .decision) fromRoutine_rep
  exact PCMBooleanClosure.disjunction _ _ (PCMBooleanClosure.complement _ hI) (checkedRoutine_rep rows h .decision)

theorem validGate_exact (rows:Kind→Word→Bool)(hr:RowsExact rows)
    (r:Routine)(F:Word)(c:Cert):
    validGate rows (encode [encodeRoutine r,F,PCMCheckerWord.encodeCert c])=
      (decisionCert r F c).isSome :=by
  unfold validGate decisionCert
  rw [fromRoutine_exact,checkedRoutine_exact rows hr,inputOK_exact]
  cases he:parseMarked .decision r.code <;> cases hf:unmark F
  all_goals simp [he,hf]
  cases hc:exactClock F r.degree c
  · simp [fullLast,hc]
  · cases hh:checkedRows .decision r.code F c <;> simp [fullLast,hc,hh,Bind.bind,Option.bind]

def gate : Word→Bool:=validGate PCMCheckedRowsNative.rowsGate
theorem gate_rep:BRep gate:=validGate_rep _ PCMCheckedRowsNative.rowsGate_rep

theorem gate_exact (r:Routine)(F:Word)(c:Cert):
    gate (encode [encodeRoutine r,F,PCMCheckerWord.encodeCert c])=(decisionCert r F c).isSome :=
  validGate_exact _ rowsExact r F c

#print axioms validGate_rep
#print axioms validGate_exact
#print axioms gate_rep
#print axioms gate_exact
end ATG.PaperII.PCMDecisionPresence
