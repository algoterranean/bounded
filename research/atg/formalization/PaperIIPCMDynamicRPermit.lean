import PaperIIPCMDynamicPermitFull
import PaperIIPCMDynamicMemberBatchExact
import PaperIIPCMCertFront1057

/-! Actual variable-ordinal supplied-member table reframe for the
literal permit predicate. Both the ordinal match and its original
unary check are explicitly native; accepted member verdicts are
exactly the original Boolean list, not a separately presumed input. -/
namespace ATG.PaperII.PCMDynamicRPermit
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordTapeStep
open PCMDynamicPayloadFields PCMDynamicMemberBatch
open PCMChecker PCMCheckerWord PCMClockedChecker PCMNativeCert ConePack
open PCMDynamicOrdinalAlgebra PCMDynamicPermitFull
set_option maxHeartbeats 400000

def ordinalCheck (w:Word):Bool:=
  PCMCertFront1057.unaryOK (ordinal w) && lengthW ordinal left w
theorem ordinalCheck_rep:BRep ordinalCheck:=
  PCMConjunctionFull.conjunction _ _
    (PCMBooleanComp.boolComp PCMCertFront1057.unaryOK ordinal PCMCertFront1057.unaryOK_rep (pfield_rep 0))
    (lengthW_rep ordinal left (pfield_rep 0) PCMLeft.left_rep)

theorem ordinalCheck_exact (r m:Nat)(F:Word)(p:Payload):
    ordinalCheck (input r m F (encodePayload p))=
      (PCMNativeCert.unary p.ordinal && (p.ordinal.length==r)) :=by
  apply Bool.eq_iff_iff.mpr
  simp only [ordinalCheck,Bool.and_eq_true,PCMCertFront1057.unaryOK_exact,
    lengthW_exact,(payload_fields _ _ _ _).1,(fields_exact _ _ _ _).1,
    List.length_replicate,beq_iff_eq]

def permitInput (w:Word):Word:=pairRaw (left w) (pairRaw (parameter w) (memberTable w))
theorem permitInput_rep:WRep permitInput:=
  PCMPairFull.pair _ _ PCMLeft.left_rep
    (PCMPairFull.pair parameter memberTable (arg_rep 0) memberTable_rep)

def permitCheck (w:Word):Bool:=liftB permitKernel (permitInput w)
theorem permitCheck_rep:BRep permitCheck:=
  PCMBooleanComp.boolComp (liftB permitKernel) permitInput permit_uniform permitInput_rep

theorem singleton_lookup (bs:List Bool) (j:Nat):
    (((bs.map (fun b=>[b]))[j]?).getD [] == [true])=bs[j]?.getD false :=by
  rw [List.getElem?_map]
  cases h:bs[j]? with
  | none=>rfl
  | some b=>cases b <;> rfl

theorem permitCheck_exact (r m:Nat)(F:Word)(p:Payload)(bs:List Bool)
    (h:memberBatch p.ordinal.length m p.members=some bs):
    permitCheck (input r m F (encodePayload p))=
      PCMExecutable.permit (fun _ j=>bs[j]?.getD false) r m :=by
  let w:=input r m F (encodePayload p)
  obtain ⟨h0,h1,_,_⟩:=fields_exact r m F (encodePayload p)
  have ht:memberTable w=encode (bs.map (fun b=>[b])):=memberTable_exact r m F p bs h
  change permitCheck w=_
  unfold permitCheck liftB permitInput
  rw [left_pair,right_pair,h0,h1,ht,List.length_replicate]
  unfold permitKernel
  rw [left_pair,right_pair]
  dsimp only
  rw [List.length_replicate,decode_complete]
  change PCMExecutable.permit (fun _ j=>((bs.map (fun b=>[b]))[j]?.getD [])==[true]) r m=_
  have he:(fun (_ j:Nat)=>((bs.map (fun b=>[b]))[j]?.getD [])==[true])=
      (fun (_ j:Nat)=>bs[j]?.getD false):=funext (fun _=>funext (singleton_lookup bs))
  rw [he]

#print axioms ordinalCheck_rep
#print axioms ordinalCheck_exact
#print axioms permitInput_rep
#print axioms permitCheck_rep
#print axioms singleton_lookup
#print axioms permitCheck_exact
end ATG.PaperII.PCMDynamicRPermit
