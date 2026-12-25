import PaperIIPCMNativeComplete
import PaperIIPCMCanonicalLaneExact
import PaperIIPCMPermitTableFull
import PaperIIPCMCertSyntaxExact
import PaperIIPCMRecordLengthOrder

/-! Actual supplied failure certificate batch with dynamic ordinal,
native certificate verification and actual raw V failure. The extra
inclusive table row is a true sentinel. No recomputation of candidate
search or semantic witness oracle occurs. -/
namespace ATG.PaperII.PCMDynamicFailureBatch
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordCompose
open PCMClockedChecker PCMEnum PCMClocked PCMDescriptor PCMNativeCert PCMCheckerWord
open PCMChecker PCMConflictVerifier PCMNativeComplete PCMEventFrontCore PCMEventFrontExact
open ConePack PCMPermitTableAlgebra
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def input (r m:Nat) (F w:Word):Word:=pairRaw (List.replicate r true) (PCMCanonicalLane.laneInput m F w)
def arg (i:Nat):Word→Word:=fun w=>nth i (right w)
theorem arg_rep (i:Nat):WRep (arg i):=PCMWordCompFull.wordComp (nth i) right (nth_rep i) PCMRight.right_rep
def field (i:Nat):Word→Word:=fun w=>nth i (arg 2 w)
theorem field_rep (i:Nat):WRep (field i):=PCMWordCompFull.wordComp (nth i) (arg 2) (nth_rep i) (arg_rep 2)
def ordinal:Word→Word:=field 0
def failureWords:Word→Word:=field 3

def rightArg (i:Nat):Word→Word:=fun w=>arg i (right w)
def rightField (i:Nat):Word→Word:=fun w=>field i (right w)
theorem rightArg_rep (i:Nat):WRep (rightArg i):=PCMWordCompFull.wordComp (arg i) right (arg_rep i) PCMRight.right_rep
theorem rightField_rep (i:Nat):WRep (rightField i):=PCMWordCompFull.wordComp (field i) right (field_rep i) PCMRight.right_rep

def selectedCert (w:Word):Word:=PCMIndexFull.lookup (pairRaw (left w) (rightField 3 w))
theorem selectedCert_rep:WRep selectedCert:=PCMWordCompFull.wordComp PCMIndexFull.lookup (fun w=>pairRaw (left w) (rightField 3 w))
  PCMIndexFull.lookup_rep (PCMPairFull.pair left (rightField 3) PCMLeft.left_rep (rightField_rep 3))

def desc (w:Word):Word:=routineOf (left w)
theorem desc_rep:WRep desc:=PCMWordCompFull.wordComp routineOf left routineOf_rep PCMLeft.left_rep

def unaryM:Word→Word:=PCMTraceDims.unaryOf (rightArg 0)
theorem unaryM_rep:WRep unaryM:=PCMTraceDims.unaryOf_rep _ (rightArg_rep 0)
def actualInput (w:Word):Word:=mark (unaryM w)
theorem actualInput_rep:WRep actualInput:=PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep unaryM_rep

def searchRecordInput:Word→Word:=packFields [desc,actualInput,selectedCert]
theorem searchRecordInput_rep:WRep searchRecordInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact desc_rep
  · exact actualInput_rep
  · exact selectedCert_rep

def outputRecord (w:Word):Word:=certificates.searchGate (searchRecordInput w)
theorem outputRecord_rep:WRep outputRecord:=PCMWordCompFull.wordComp certificates.searchGate searchRecordInput certificates.search_rep searchRecordInput_rep
def present (w:Word):Bool:=eqConst [true] (nth 0 (outputRecord w))
theorem present_rep:BRep present:=PCMBooleanComp.boolComp (eqConst [true]) (fun w=>nth 0 (outputRecord w)) (eqConst_rep [true])
  (PCMWordCompFull.wordComp (nth 0) outputRecord (nth_rep 0) outputRecord_rep)
def rejects (w:Word):Bool:= !verifyPair (pairRaw (rightArg 1 w) (nth 1 (outputRecord w)))
theorem rejects_rep:BRep rejects:=PCMBooleanClosure.complement (fun w=>verifyPair (pairRaw (rightArg 1 w) (nth 1 (outputRecord w)))) (
  PCMBooleanComp.boolComp verifyPair (fun w=>pairRaw (rightArg 1 w) (nth 1 (outputRecord w))) PCMVerifyFull.verify
    (PCMPairFull.pair _ _ (rightArg_rep 1)
      (PCMWordCompFull.wordComp (nth 1) outputRecord (nth_rep 1) outputRecord_rep)))

def validFail (w:Word):Bool:=certSyntax (selectedCert w) && present w && rejects w
theorem validFail_rep:BRep validFail:=
  PCMConjunctionFull.conjunction (fun w=>certSyntax (selectedCert w) && present w) rejects (PCMConjunctionFull.conjunction (fun w=>certSyntax (selectedCert w)) present
    (PCMBooleanComp.boolComp certSyntax selectedCert certSyntax_rep selectedCert_rep) present_rep) rejects_rep

def rowCheck (w:Word):Bool:=PCMRecordLengthOrder.lenLE (rightField 0) left w || validFail w
theorem rowCheck_rep:BRep rowCheck:=PCMBooleanClosure.disjunction (PCMRecordLengthOrder.lenLE (rightField 0) left) validFail
  (PCMRecordLengthOrder.lenLE_rep _ _ (rightField_rep 0) PCMLeft.left_rep) validFail_rep

def countW (w:Word):Word:=PCMListCountFull.listLength (failureWords w)
theorem countW_rep:WRep countW:=PCMWordCompFull.wordComp PCMListCountFull.listLength failureWords PCMListCountFull.count_rep (field_rep 3)
def properLength (w:Word):Bool:=lengthEq (pairRaw (countW w) (ordinal w))
theorem properLength_rep:BRep properLength:=PCMBooleanComp.boolComp lengthEq (fun w=>pairRaw (countW w) (ordinal w)) lengthEq_rep
  (PCMPairFull.pair countW ordinal countW_rep (field_rep 0))

def batch (w:Word):Bool:=properLength w && allOf rowCheck ordinal id w
theorem batch_rep:BRep batch:=PCMConjunctionFull.conjunction properLength (allOf rowCheck ordinal id) properLength_rep
  (allOf_rep PCMPermitTableFull.table rowCheck ordinal id rowCheck_rep (field_rep 0) PCMIdentity.identity_rep)

def failedCert (m:Nat) (F:Word) (j:Nat) (c:Cert):Bool:=
  match searchCert (routineAt j) (PCMBatch.unaryInput m) c with
  | none=>false
  | some w=> !RawParser.verify F w

theorem failAux_iff (m:Nat) (F:Word) (i:Nat) (cs:List Cert) :
    failAux m F i cs=true ↔ ∀ j c,cs[j]?=some c→failedCert m F (i+j) c=true :=by
  induction cs generalizing i with
  | nil=>simp [failAux]
  | cons c cs ih=>
    have he:failAux m F i (c::cs)= (failedCert m F i c && failAux m F (i+1) cs):=by
      cases hs:searchCert (routineAt i) (PCMBatch.unaryInput m) c <;> simp [failAux,failedCert,hs]
    rw [he,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨hc,ht⟩ j x hx
      cases j with
      | zero=>
        have h:x=c:=by simpa using hx.symm
        subst x
        simpa using hc
      | succ j=>have hh:cs[j]?=some x:=by simpa using hx
                simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht j x hh
    · intro h
      refine ⟨by simpa using h 0 c rfl,?_⟩
      intro j x hx
      have hh:=h (j+1) x (by simpa using hx)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem input_fields (r m:Nat) (F:Word) (p:Payload):
    arg 0 (input r m F (encodePayload p))=List.replicate m true ∧
    arg 1 (input r m F (encodePayload p))=F ∧
    ordinal (input r m F (encodePayload p))=p.ordinal ∧
    failureWords (input r m F (encodePayload p))=encode (p.failures.map encodeCert) :=by
  have h0:nth 0 (PCMCanonicalLane.laneInput m F (encodePayload p))=List.replicate m true:=nth_encode _ _ (by simp)
  have h1:nth 1 (PCMCanonicalLane.laneInput m F (encodePayload p))=F:=nth_encode _ _ (by simp)
  have h2:nth 2 (PCMCanonicalLane.laneInput m F (encodePayload p))=encodePayload p:=nth_encode _ _ (by simp)
  have h3:nth 0 (encodePayload p)=p.ordinal:=nth_encode _ _ (by simp)
  have h4:nth 3 (encodePayload p)=encode (p.failures.map encodeCert):=nth_encode _ _ (by simp)
  simp [input,arg,field,ordinal,failureWords,left_pair,right_pair,h0,h1,h2,h3,h4]

theorem validFail_exact (r m j:Nat) (F:Word) (p:Payload) (c:Cert) (hc:p.failures[j]?=some c):
    validFail (pairRaw (List.replicate j true) (input r m F (encodePayload p)))=failedCert m F j c :=by
  let w:=input r m F (encodePayload p)
  let x:=pairRaw (List.replicate j true) w
  obtain ⟨h0,h1,h2,h3⟩:=input_fields r m F p
  have hL:left x=List.replicate j true:=left_pair _ _
  have hR:right x=w:=right_pair _ _
  have hC:selectedCert x=encodeCert c:=by
    rw [selectedCert,hL,rightField,hR,show field 3 w=failureWords w by rfl,show failureWords w=_ from h3,
      PCMIndexFull.lookup_encoded]
    simp [hc]
  have hD:desc x=encodeRoutine (routineAt j):=by rw [desc,hL,routineOf_exact];simp
  have hM:actualInput x=PCMBatch.unaryInput m:=by
    simp [actualInput,unaryM,PCMTraceDims.unaryOf,rightArg,hR,show arg 0 w=_ from h0,PCMBatch.unaryInput]
  have hF:rightArg 1 x=F:=by rw [rightArg,hR];exact h1
  have hI:searchRecordInput x=encode [encodeRoutine (routineAt j),PCMBatch.unaryInput m,encodeCert c]:=by
    simp [searchRecordInput,packFields,hC,hD,hM]
  have hO:outputRecord x=optionalOutput (searchCert (routineAt j) (PCMBatch.unaryInput m) c):=by
    rw [outputRecord,hI,certificates.search_exact]
  have hsyn:certSyntax (selectedCert x)=true:=by
    rw [hC]
    exact (certSyntax_exact _).mpr (by simp [decodeCert_complete])
  change validFail x=_
  simp only [validFail,hsyn,Bool.true_and]
  cases he:searchCert (routineAt j) (PCMBatch.unaryInput m) c with
  | none=>
    have hN:nth 0 (optionalOutput none)=[false]:=nth_encode _ _ (by simp [optionalOutput])
    simp [present,hO,he,hN,eqConst,failedCert]
  | some out=>
    have hP:nth 0 (optionalOutput (some out))=[true]:=nth_encode _ _ (by simp [optionalOutput])
    have hOut:nth 1 (optionalOutput (some out))=out:=nth_encode _ _ (by simp [optionalOutput])
    simp [present,rejects,hF,hO,he,hP,hOut,eqConst,verifyPair,left_pair,right_pair,failedCert]

theorem batch_exact (r m:Nat) (F:Word) (p:Payload):
    batch (input r m F (encodePayload p))=firstFail p.ordinal.length m F p.failures :=by
  let w:=input r m F (encodePayload p)
  obtain ⟨h0,h1,h2,h3⟩:=input_fields r m F p
  have hl:properLength w=(p.failures.length==p.ordinal.length):=by
    simp [properLength,lengthEq,left_pair,right_pair,countW,PCMListCountFull.listLength,
      show failureWords w=_ from h3,show ordinal w=_ from h2,decode_complete]
  change batch w=_
  rw [batch,hl,firstFail]
  by_cases hz:p.failures.length=p.ordinal.length
  · simp only [hz,beq_self_eq_true,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [allOf_exact,failAux_iff]
    change (∀ i≤(ordinal w).length,rowCheck (pairRaw (List.replicate i true) (id w))=true) ↔ _
    rw [show ordinal w=p.ordinal from h2]
    constructor
    · intro h j c hc
      have hj:j<p.failures.length:=(List.getElem?_eq_some_iff.mp hc).choose
      have hh:=h j (by omega)
      have hsent:PCMRecordLengthOrder.lenLE (rightField 0) left
          (pairRaw (List.replicate j true) (id w))=false:=by
        apply Bool.eq_false_iff.mpr
        intro ha
        have he:= (PCMRecordLengthOrder.lenLE_exact _ _ _).mp ha
        rw [rightField,right_pair,left_pair,List.length_replicate] at he
        change (ordinal w).length≤j at he
        rw [show ordinal w=p.ordinal from h2] at he
        omega
      change rowCheck (pairRaw (List.replicate j true) w)=true at hh
      rw [Nat.zero_add]
      unfold rowCheck at hh
      rw [show PCMRecordLengthOrder.lenLE (rightField 0) left (pairRaw (List.replicate j true) w)=false from hsent,
        Bool.false_or,show validFail (pairRaw (List.replicate j true) w)=failedCert m F j c from validFail_exact r m j F p c hc] at hh
      exact hh
    · intro h j hj
      by_cases he:j=p.ordinal.length
      · have hsent:PCMRecordLengthOrder.lenLE (rightField 0) left
          (pairRaw (List.replicate j true) (id w))=true:=by
          apply (PCMRecordLengthOrder.lenLE_exact _ _ _).mpr
          rw [rightField,right_pair,left_pair,List.length_replicate]
          change (ordinal w).length≤j
          rw [show ordinal w=p.ordinal from h2,he]
        unfold rowCheck
        rw [hsent,Bool.true_or]
      · have hj':j<p.failures.length:=by omega
        have hc:p.failures[j]?=some p.failures[j]:=List.getElem?_eq_getElem hj'
        have hh:=h j p.failures[j] hc
        unfold rowCheck
        rw [show validFail (pairRaw (List.replicate j true) (id w))=failedCert m F j p.failures[j] from validFail_exact r m j F p p.failures[j] hc,
          show failedCert m F j p.failures[j]=true by simpa using hh,Bool.or_true]
  · rw [show (p.failures.length == p.ordinal.length)=false by simp [hz],Bool.false_and,Bool.false_and]

#print axioms arg_rep
#print axioms field_rep
#print axioms rightArg_rep
#print axioms rightField_rep
#print axioms selectedCert_rep
#print axioms desc_rep
#print axioms unaryM_rep
#print axioms actualInput_rep
#print axioms searchRecordInput_rep
#print axioms outputRecord_rep
#print axioms present_rep
#print axioms rejects_rep
#print axioms validFail_rep
#print axioms rowCheck_rep
#print axioms countW_rep
#print axioms properLength_rep
#print axioms batch_rep
#print axioms failAux_iff
#print axioms input_fields
#print axioms validFail_exact
#print axioms batch_exact
end ATG.PaperII.PCMDynamicFailureBatch
