import PaperIIPCMDynamicPayloadSyntaxExact
import PaperIIPCMDynamicRPermit
import PaperIIPCMDynamicFailureBatch
import PaperIIPCMFixedLane

/-! Complete literal dynamic PCM negative checker, one fixed ordinary
native decision machine for every ordinal and every supplied original
certificate. All syntax and clocked certificate validity checks are
genuine. No per-ordinal acceptance label or compiler choice remains. -/
namespace ATG.PaperII.PCMDynamicRFull
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMDynamicPayloadFields PCMDynamicPayloadSyntax PCMDynamicRPermit
open PCMDynamicMemberBatch PCMPayloadRoundTrip
open PCMChecker PCMCheckerWord PCMNativeCert PCMClockedChecker PCMFixedLane
set_option maxHeartbeats 500000

def gate : Word→Bool :=
  allChecks [payloadSyntax,ordinalCheck,memberGate,permitCheck,qCheck,
    PCMDynamicFailureBatch.batch]

theorem gate_rep:BRep gate:=by
  unfold gate
  apply allChecks_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact payloadSyntax_rep
  · exact ordinalCheck_rep
  · exact memberGate_rep
  · exact permitCheck_rep
  · exact qCheck_rep
  · exact PCMDynamicFailureBatch.batch_rep

theorem gate_encoded (r m:Nat)(F:Word)(p:Payload):
    gate (input r m F (encodePayload p))=RLane r m F (encodePayload p) :=by
  let w:=input r m F (encodePayload p)
  have hs:payloadSyntax w=true:=by rw [show w=input r m F (encodePayload p) by rfl,payloadSyntax_exact,decodePayload_complete];rfl
  have ho:ordinalCheck w=(unary p.ordinal && (p.ordinal.length==r)):=ordinalCheck_exact _ _ _ _
  have hm:memberGate w=(memberBatch p.ordinal.length m p.members).isSome:=memberGate_exact _ _ _ _
  have hq:qCheck w=(PCMClocked.decisionCert (PCMEnum.specAt p.ordinal.length).2.1
    (queryInput m F p.baseCert) p.acceptance==some true):=qCheck_exact _ _ _ _
  have hf:PCMDynamicFailureBatch.batch w=firstFail p.ordinal.length m F p.failures:=
    PCMDynamicFailureBatch.batch_exact r m F p
  change gate w=_
  unfold gate allChecks RLane PCMExecutable.checker
  rw [decodePayload_complete]
  simp only [List.all_cons,List.all_nil,Bool.and_true,hs,Bool.true_and,ho,hm,hq,hf]
  by_cases hu:unary p.ordinal=true
  · rw [hu]
    simp only [Bool.true_and,if_true]
    by_cases he:p.ordinal.length=r
    · rw [←he]
      simp only [beq_self_eq_true,Bool.true_and]
      cases hb:memberBatch p.ordinal.length m p.members with
      | none=>simp [hb]
      | some bs=>
        have hp:permitCheck w=PCMExecutable.permit (fun _ j=>bs[j]?.getD false) p.ordinal.length m:=by
          rw [he]
          exact permitCheck_exact r m F p bs hb
        simp only [hb,Option.isSome_some,Bool.true_and,hp,Bool.and_assoc]
    · have hfalse:(p.ordinal.length==r)=false:=beq_eq_false_iff_ne.mpr he
      simp [hfalse]
  · have hfalse:unary p.ordinal=false:=Bool.eq_false_iff.mpr hu
    simp [hfalse]

theorem gate_exact (r m:Nat)(F w:Word):
    gate (input r m F w)=RLane r m F w :=by
  cases hd:decodePayload w with
  | none=>
    have hs:payloadSyntax (input r m F w)=false:=by rw [payloadSyntax_exact,hd];rfl
    simp [gate,allChecks,hs,RLane,hd]
  | some p=>
    rw [←decodePayload_sound hd]
    exact gate_encoded r m F p

/-- Original triple input, omitting an externally specified ordinal:
derive that ordinal from the actual payload field. This verifies the
original unindexed R, including malformed certificate rejection. -/
def addOrdinal (w:Word):Word:=
  pairRaw (List.replicate (nth 0 (nth 2 w)).length true) w
theorem addOrdinal_rep:WRep addOrdinal:=
  PCMPairFull.pair _ _ (PCMTraceDims.unaryOf_rep _ (compose_nth_rep 0 2)) PCMIdentity.identity_rep

def originalGate : Word→Bool:=fun w=>gate (addOrdinal w)
theorem originalGate_rep:BRep originalGate:=
  PCMBooleanComp.boolComp gate addOrdinal gate_rep addOrdinal_rep

theorem originalGate_exact (m:Nat)(F w:Word):
    originalGate (PCMCanonicalLane.laneInput m F w)=PCMExecutable.R m F w :=by
  have h2:nth 2 (PCMCanonicalLane.laneInput m F w)=w:=nth_encode _ _ (by simp)
  unfold originalGate addOrdinal
  rw [h2]
  change gate (input (nth 0 w).length m F w)=_
  rw [gate_exact]
  cases hd:decodePayload w with
  | none=>simp [RLane,PCMExecutable.R,hd]
  | some p=>
    have he:nth 0 w=p.ordinal:=by rw [←decodePayload_sound hd];exact nth_encode _ _ (by simp)
    simp [RLane,PCMExecutable.R,hd,he]

#print axioms gate_rep
#print axioms gate_encoded
#print axioms gate_exact
#print axioms addOrdinal_rep
#print axioms originalGate_rep
#print axioms originalGate_exact
end ATG.PaperII.PCMDynamicRFull
