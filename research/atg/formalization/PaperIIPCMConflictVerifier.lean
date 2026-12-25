import PaperIIPCMConflictCandidate
import PaperIIPCMEventInputs

/-! A literal conflict word is checked by its actual three supplied
certificate validators, plus the already checked raw CNF assignment
verifier. The validators are explicit native representation premises
with exact semantics on canonical certificate inputs, not an event oracle. -/
namespace ATG.PaperII.PCMConflictVerifier
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal
open ConePack PCMEnum PCMNativeCert PCMCheckerWord PCMClocked PCMLiteralLearner
open PCMEventInputs PCMEventFrontExact PCMEventFrontCore PCMEventRoundTrip PCMConflictCandidate
set_option maxHeartbeats 1000000

def optionalOutput (o:Option Word):Word:=
  match o with
  | none=>encode [[false],[]]
  | some w=>encode [[true],w]

structure CertificateKernels where
  decisionGate : Word→Bool
  searchGate : Word→Word
  decision_rep : BRep decisionGate
  search_rep : WRep searchGate
  decision_exact : ∀ r F c, decisionGate (encode [encodeRoutine r,F,encodeCert c]) =
    (decisionCert r F c == some true)
  search_exact : ∀ r F c, searchGate (encode [encodeRoutine r,F,encodeCert c]) =
    optionalOutput (searchCert r F c)

def searchRecord (K:CertificateKernels)(w:Word):Word:=K.searchGate (hInput w)
theorem searchRecord_rep (K:CertificateKernels):WRep (searchRecord K):=
  PCMWordCompFull.wordComp K.searchGate hInput K.search_rep hInput_rep

def present (K:CertificateKernels)(w:Word):Bool:=eqConst [true] (nth 0 (searchRecord K w))
theorem present_rep (K:CertificateKernels):BRep (present K):=
  PCMBooleanComp.boolComp (eqConst [true]) _ (eqConst_rep [true])
    (PCMWordCompFull.wordComp (nth 0) (searchRecord K) (nth_rep 0) (searchRecord_rep K))

def witnessWord (K:CertificateKernels)(w:Word):Word:=nth 1 (searchRecord K w)
theorem witnessWord_rep (K:CertificateKernels):WRep (witnessWord K):=
  PCMWordCompFull.wordComp (nth 1) (searchRecord K) (nth_rep 1) (searchRecord_rep K)

def witnessCheck (K:CertificateKernels)(w:Word):Bool:=verifyPair (pairRaw (nth 3 w) (witnessWord K w))
theorem witnessCheck_rep (K:CertificateKernels):BRep (witnessCheck K):=
  PCMBooleanComp.boolComp verifyPair _ PCMVerifyFull.verify
    (PCMPairFull.pair _ _ (nth_rep 3) (witnessWord_rep K))

def conflictCheck (K:CertificateKernels)(w:Word):Bool:=
  conflictSyntax w && K.decisionGate (sInput w) && K.decisionGate (qInput w) &&
    present K w && witnessCheck K w

theorem conflictCheck_rep (K:CertificateKernels):BRep (conflictCheck K):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _
        (PCMConjunctionFull.conjunction _ _ conflictSyntax_rep
          (PCMBooleanComp.boolComp K.decisionGate sInput K.decision_rep sInput_rep))
        (PCMBooleanComp.boolComp K.decisionGate qInput K.decision_rep qInput_rep))
      (present_rep K)) (witnessCheck_rep K)

theorem conflictCheck_encoded (K:CertificateKernels)(c:ConflictData):
    conflictCheck K (encodeConflict c)=verifyConflict c:=by
  obtain ⟨hs,hq,hh,_,_⟩:=conflict_extract c
  have h3:nth 3 (encodeConflict c)=c.F:=nth_encode _ _ (by simp [encodeConflict])
  have hsyn:conflictSyntax (encodeConflict c)=true:=
    (conflictSyntax_exact _).mpr (by simp [decodeConflict_complete])
  have hsearch:searchRecord K (encodeConflict c)=optionalOutput
      (searchCert (routineAt c.j.length) (PCMBatch.unaryInput c.m.length) c.hCert):=by
    rw [searchRecord,hh,K.search_exact]
  simp only [conflictCheck,hsyn,hs,hq,K.decision_exact,Bool.true_and,verifyConflict]
  cases he:searchCert (routineAt c.j.length) (PCMBatch.unaryInput c.m.length) c.hCert with
  | none=>
    have h0:nth 0 (optionalOutput none)=[false]:=nth_encode _ _ (by simp [optionalOutput])
    simp [present,hsearch,he,h0,eqConst]
  | some out=>
    have h0:nth 0 (optionalOutput (some out))=[true]:=nth_encode _ _ (by simp [optionalOutput])
    have h1:nth 1 (optionalOutput (some out))=out:=nth_encode _ _ (by simp [optionalOutput])
    simp [present,witnessCheck,witnessWord,hsearch,he,h0,h1,h3,eqConst,verifyPair,left_pair,right_pair]

theorem conflictCheck_exact (K:CertificateKernels)(w:Word):
    conflictCheck K w=verifyConflictWord w :=by
  cases h:decodeConflict w with
  | none=>
    have hfalse:conflictSyntax w=false:=by
      cases hs:conflictSyntax w with
      | false=>rfl
      | true=>have :=(conflictSyntax_exact w).mp hs; simp [h] at this
    simp [conflictCheck,verifyConflictWord,hfalse,h]
  | some c=>
    rw [←decodeConflict_sound h,conflictCheck_encoded]
    simp [verifyConflictWord,decodeConflict_complete]

theorem verifyConflictWord_rep (K:CertificateKernels):BRep verifyConflictWord:=by
  have h:=conflictCheck_rep K
  rwa [funext (conflictCheck_exact K)] at h

theorem conflictCandidate_of_certificates (K:CertificateKernels)(r:Nat):
    BRep (PCMEventDiscovery.conflictCandidate r):=
  conflictCandidate_rep r (verifyConflictWord_rep K)

#print axioms searchRecord_rep
#print axioms present_rep
#print axioms witnessWord_rep
#print axioms witnessCheck_rep
#print axioms conflictCheck_rep
#print axioms conflictCheck_encoded
#print axioms conflictCheck_exact
#print axioms verifyConflictWord_rep
#print axioms conflictCandidate_of_certificates
end ATG.PaperII.PCMConflictVerifier
