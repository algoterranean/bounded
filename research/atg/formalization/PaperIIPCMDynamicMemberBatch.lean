import PaperIIPCMDynamicPayloadFields
import PaperIIPCMDecisionPresence
import PaperIIPCMPermitTableFull
import PaperIIPCMListCountFull
import PaperIIPCMCertSyntaxExact

/-! Actual dynamically indexed membership certificate batch. Each
literal member certificate is validated at the true corresponding
unary input; both genuine YES and NO are valid, while a bad supplied
history is not silently counted as NO. Native table output is the
actual list of Boolean verdict words used by permit. -/
namespace ATG.PaperII.PCMDynamicMemberBatch
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordTapeStep
open PCMDynamicPayloadFields PCMNativeComplete PCMNativeCert PCMClocked PCMClockedChecker
open PCMEnum PCMChecker PCMCheckerWord ConePack PCMPermitTableAlgebra PCMDescriptor
open PCMEventFrontCore PCMEventFrontExact
set_option maxHeartbeats 400000

def memberCert:Word→Word:=fun w=>PCMIndexFull.lookup (pairRaw (left w) (memberWords (right w)))
theorem memberCert_rep:WRep memberCert:=by
  have hm:WRep (fun w=>memberWords (right w)):=PCMWordCompFull.wordComp memberWords right (pfield_rep 1) PCMRight.right_rep
  exact PCMWordCompFull.wordComp PCMIndexFull.lookup _
    PCMIndexFull.lookup_rep (PCMPairFull.pair _ _ PCMLeft.left_rep hm)

def memberRoutine:Word→Word:=fun w=>sDesc (right w)
theorem memberRoutine_rep:WRep memberRoutine:=
  PCMWordCompFull.wordComp sDesc right sDesc_rep PCMRight.right_rep

def memberUnary:Word→Word:=fun w=>mark (List.replicate (left w).length true)
theorem memberUnary_rep:WRep memberUnary:=
  PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep
    (PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) left ProducerBasic.unary_rep PCMLeft.left_rep)

def localInput:Word→Word:=packFields [memberRoutine,memberUnary,memberCert]
theorem localInput_rep:WRep localInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact memberRoutine_rep
  · exact memberUnary_rep
  · exact memberCert_rep

def localValid:Word→Bool:=fun w=>certSyntax (memberCert w) && PCMDecisionPresence.gate (localInput w)
theorem localValid_rep:BRep localValid:=
  PCMConjunctionFull.conjunction _ _
    (PCMBooleanComp.boolComp certSyntax memberCert certSyntax_rep memberCert_rep)
    (PCMBooleanComp.boolComp PCMDecisionPresence.gate localInput PCMDecisionPresence.gate_rep localInput_rep)

def localBit:Word→Bool:=fun w=>certificates.decisionGate (localInput w)
theorem localBit_rep:BRep localBit:=
  PCMBooleanComp.boolComp certificates.decisionGate localInput certificates.decision_rep localInput_rep

def expectedLength:Word→Word:=fun w=>parameter w++[true]
theorem expectedLength_rep:WRep expectedLength:=
  ProducerClockFields.append_rep _ _ (arg_rep 0) (ProducerBasic.const_rep [true])
def actualLength:Word→Word:=fun w=>PCMListCountFull.listLength (memberWords w)
theorem actualLength_rep:WRep actualLength:=
  PCMWordCompFull.wordComp PCMListCountFull.listLength memberWords PCMListCountFull.count_rep (pfield_rep 1)
def memberGate:Word→Bool:=fun w=>lengthW actualLength expectedLength w &&
  allOf localValid parameter id w
theorem memberGate_rep:BRep memberGate:=
  PCMConjunctionFull.conjunction _ _ (lengthW_rep _ _ actualLength_rep expectedLength_rep)
    (allOf_rep PCMPermitTableFull.table _ _ _ localValid_rep (arg_rep 0) PCMIdentity.identity_rep)

def memberTable:Word→Word:=boolTable localBit parameter id
theorem memberTable_rep:WRep memberTable:=
  boolTable_rep PCMPermitTableFull.table _ _ _ localBit_rep (arg_rep 0) PCMIdentity.identity_rep

theorem cert_at (r m j:Nat)(F:Word)(p:Payload)(hj:j<p.members.length):
    memberCert (pairRaw (List.replicate j true) (input r m F (encodePayload p)))=
      encodeCert p.members[j] :=by
  simp only [memberCert,left_pair,right_pair,(payload_fields _ _ _ _).2.1,PCMIndexFull.lookup_encoded,
    List.length_replicate,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]

theorem localInput_exact (r m j:Nat)(F:Word)(p:Payload)(hj:j<p.members.length):
    localInput (pairRaw (List.replicate j true) (input r m F (encodePayload p)))=
      encode [encodeRoutine (specAt p.ordinal.length).1,PCMBatch.unaryInput j,encodeCert p.members[j]] :=by
  let w:=input r m F (encodePayload p)
  have hd:descriptor w=encode [encodeRoutine (specAt p.ordinal.length).1,
      encodeRoutine (specAt p.ordinal.length).2.1,(specAt p.ordinal.length).2.2]:=by
    unfold descriptor w
    rw [(payload_fields r m F p).1,specOf_exact]
  have hs:sDesc w=encodeRoutine (specAt p.ordinal.length).1:=by
    rw [sDesc,hd];exact nth_encode _ _ (by simp)
  change localInput (pairRaw (List.replicate j true) w)=_
  simp [localInput,packFields,memberRoutine,memberUnary,right_pair,left_pair,hs,w,PCMBatch.unaryInput,cert_at r m j F p hj]

theorem localValid_exact (r m j:Nat)(F:Word)(p:Payload)(hj:j<p.members.length):
    localValid (pairRaw (List.replicate j true) (input r m F (encodePayload p)))=
      (decisionCert (specAt p.ordinal.length).1 (PCMBatch.unaryInput j) p.members[j]).isSome :=by
  rw [localValid,cert_at _ _ _ _ _ hj,localInput_exact _ _ _ _ _ hj,PCMDecisionPresence.gate_exact]
  have h:certSyntax (encodeCert p.members[j])=true:=(certSyntax_exact _).mpr (by simp [decodeCert_complete])
  rw [h,Bool.true_and]

theorem localBit_exact (r m j:Nat)(F:Word)(p:Payload)(hj:j<p.members.length):
    localBit (pairRaw (List.replicate j true) (input r m F (encodePayload p)))=
      (decisionCert (specAt p.ordinal.length).1 (PCMBatch.unaryInput j) p.members[j]==some true):=by
  rw [localBit,localInput_exact _ _ _ _ _ hj,certificates.decision_exact]

#print axioms memberCert_rep
#print axioms memberRoutine_rep
#print axioms memberUnary_rep
#print axioms localInput_rep
#print axioms localValid_rep
#print axioms localBit_rep
#print axioms expectedLength_rep
#print axioms actualLength_rep
#print axioms memberGate_rep
#print axioms memberTable_rep
#print axioms cert_at
#print axioms localInput_exact
#print axioms localValid_exact
#print axioms localBit_exact
end ATG.PaperII.PCMDynamicMemberBatch
