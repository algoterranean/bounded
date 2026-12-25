import PaperIIPCMCanonicalLaneExact
import PaperIIPCMEventInputs
import PaperIIPCMNativeComplete

/-! Literal actual dynamic PCM query fields. The ordinal is a supplied
first raw pair field, followed by the original ConePack triple of
parameter length, physical formula and actual certificate. No model
oracle or dynamic code evaluation is used by field extraction. -/
namespace ATG.PaperII.PCMDynamicPayloadFields
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordHeadStep PCMRecordLocal
open PCMNativeCert PCMCheckerWord PCMChecker PCMClockedChecker PCMEnum PCMDescriptor
open ConePack PCMClocked PCMNativeComplete
set_option maxHeartbeats 600000

def input (r m:Nat)(F w:Word):Word:=
  pairRaw (List.replicate r true) (PCMCanonicalLane.laneInput m F w)

def parameter:Word→Word:=fun w=>nth 0 (right w)
def formula:Word→Word:=fun w=>nth 1 (right w)
def payload:Word→Word:=fun w=>nth 2 (right w)
def pfield (i:Nat):Word→Word:=fun w=>nth i (payload w)
def ordinal:Word→Word:=pfield 0
def memberWords:Word→Word:=pfield 1
def acceptance:Word→Word:=pfield 2
def failureWords:Word→Word:=pfield 3
def base:Word→Word:=pfield 4

theorem arg_rep (i:Nat):WRep (fun w=>nth i (right w)):=
  PCMWordCompFull.wordComp (nth i) right (nth_rep i) PCMRight.right_rep
theorem pfield_rep (i:Nat):WRep (pfield i):=
  PCMWordCompFull.wordComp (nth i) payload (nth_rep i) (arg_rep 2)

theorem fields_exact (r m:Nat)(F w:Word):
    left (input r m F w)=List.replicate r true ∧
    parameter (input r m F w)=List.replicate m true ∧
    formula (input r m F w)=F ∧ payload (input r m F w)=w :=by
  have h0:nth 0 (PCMCanonicalLane.laneInput m F w)=List.replicate m true:=nth_encode _ _ (by simp)
  have h1:nth 1 (PCMCanonicalLane.laneInput m F w)=F:=nth_encode _ _ (by simp)
  have h2:nth 2 (PCMCanonicalLane.laneInput m F w)=w:=nth_encode _ _ (by simp)
  simp [input,parameter,formula,payload,left_pair,right_pair,h0,h1,h2]

theorem payload_fields (r m:Nat)(F:Word)(p:Payload):
    ordinal (input r m F (encodePayload p))=p.ordinal ∧
    memberWords (input r m F (encodePayload p))=encode (p.members.map encodeCert) ∧
    acceptance (input r m F (encodePayload p))=encodeCert p.acceptance ∧
    failureWords (input r m F (encodePayload p))=encode (p.failures.map encodeCert) ∧
    base (input r m F (encodePayload p))=p.baseCert :=by
  have hp:payload (input r m F (encodePayload p))=encodePayload p:=(fields_exact _ _ _ _).2.2.2
  unfold ordinal memberWords acceptance failureWords base pfield
  rw [hp]
  exact ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),
    nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

def descriptor:Word→Word:=fun w=>specOf (ordinal w)
def sDesc:Word→Word:=fun w=>nth 0 (descriptor w)
def qDesc:Word→Word:=fun w=>nth 1 (descriptor w)
theorem descriptor_rep:WRep descriptor:=
  PCMWordCompFull.wordComp specOf ordinal specOf_rep (pfield_rep 0)
theorem sDesc_rep:WRep sDesc:=PCMWordCompFull.wordComp (nth 0) descriptor (nth_rep 0) descriptor_rep
theorem qDesc_rep:WRep qDesc:=PCMWordCompFull.wordComp (nth 1) descriptor (nth_rep 1) descriptor_rep

def unaryParam:Word→Word:=PCMTraceDims.unaryOf parameter
theorem unaryParam_rep:WRep unaryParam:=PCMTraceDims.unaryOf_rep _ (arg_rep 0)
def queryInner:Word→Word:=fun w=>mark (pairRaw (formula w) (base w))
theorem queryInner_rep:WRep queryInner:=PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep
  (PCMPairFull.pair formula base (arg_rep 1) (pfield_rep 4))
def query:Word→Word:=fun w=>mark (pairRaw (unaryParam w) (queryInner w))
theorem query_rep:WRep query:=PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep
  (PCMPairFull.pair unaryParam queryInner unaryParam_rep queryInner_rep)

def qInput:Word→Word:=packFields [qDesc,query,acceptance]
theorem qInput_rep:WRep qInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact qDesc_rep
  · exact query_rep
  · exact pfield_rep 2

theorem qInput_exact (r m:Nat)(F:Word)(p:Payload):
    qInput (input r m F (encodePayload p))=
      encode [encodeRoutine (specAt p.ordinal.length).2.1,queryInput m F p.baseCert,encodeCert p.acceptance] :=by
  let w:=input r m F (encodePayload p)
  obtain ⟨_,hM,hF,_⟩:=fields_exact r m F (encodePayload p)
  obtain ⟨hO,_,hA,_,hB⟩:=payload_fields r m F p
  have hd:descriptor w=encode [encodeRoutine (specAt p.ordinal.length).1,
      encodeRoutine (specAt p.ordinal.length).2.1,(specAt p.ordinal.length).2.2]:=by
    unfold descriptor w
    rw [hO,specOf_exact]
  have hQ:qDesc w=encodeRoutine (specAt p.ordinal.length).2.1:=by
    rw [qDesc,hd];exact nth_encode _ _ (by simp)
  change qInput w=_
  simp [qInput,packFields,hQ,query,unaryParam,PCMTraceDims.unaryOf,queryInner,w,hM,hF,hB,hA,queryInput,mark_pairRaw]

def qCheck:Word→Bool:=fun w=>certificates.decisionGate (qInput w)
theorem qCheck_rep:BRep qCheck:=
  PCMBooleanComp.boolComp certificates.decisionGate qInput certificates.decision_rep qInput_rep
theorem qCheck_exact (r m:Nat)(F:Word)(p:Payload):
    qCheck (input r m F (encodePayload p))=
    (decisionCert (specAt p.ordinal.length).2.1 (queryInput m F p.baseCert) p.acceptance==some true):=by
  rw [qCheck,qInput_exact,certificates.decision_exact]

#print axioms arg_rep
#print axioms pfield_rep
#print axioms fields_exact
#print axioms payload_fields
#print axioms descriptor_rep
#print axioms sDesc_rep
#print axioms qDesc_rep
#print axioms unaryParam_rep
#print axioms queryInner_rep
#print axioms query_rep
#print axioms qInput_rep
#print axioms qInput_exact
#print axioms qCheck_rep
#print axioms qCheck_exact
end ATG.PaperII.PCMDynamicPayloadFields
