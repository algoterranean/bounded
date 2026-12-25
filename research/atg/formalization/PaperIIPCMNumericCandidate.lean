import PaperIIPCMNumericEventSemantics
import PaperIIPCMConflictVerifier
import PaperIIPCMConditionalWord
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMNumericCandidate
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHeadStep PCMRecordTapeStep PCMRecordCompose
open PCMNativeCert PCMCheckerWord PCMEnum ConePack PCMClockIndexed PCMEventInputs PCMLiteralLearner PCMEventRoundTrip
open PCMNumericTrace PCMNumericEventSemantics PCMEventAnswer PCMConflictVerifier

/-- Exact genuine native first-accept certificate validation/output.
The return is the marked terminal word itself, not a presumed number;
a separate check below enforces the original unmark requirement. -/
structure FirstAcceptKernel where
  gate : Word→Word
  rep : WRep gate
  exact_gate : ∀ E F c,gate (encode [E,F,encodeCert c])=optionalOutput (firstAccept E F c)

def eventPart (w:Word):Word:=nth 1 w
def conflictPart (w:Word):Word:=nth 0 (eventPart w)
def indexPart (i:Nat)(w:Word):Word:=nth i (conflictPart w)
theorem eventPart_rep:WRep eventPart:=nth_rep 1
theorem conflictPart_rep:WRep conflictPart:=
  PCMWordCompFull.wordComp (nth 0) eventPart (nth_rep 0) eventPart_rep
theorem indexPart_rep (i:Nat):WRep (indexPart i):=
  PCMWordCompFull.wordComp (nth i) conflictPart (nth_rep i) conflictPart_rep

def baseReady (K:CertificateKernels)(r:Nat)(w:Word):Bool:=
  event2 (eventPart w) && conflictCheck K (conflictPart w) &&
  lengthW (indexPart 0) (fun _=>List.replicate r true) w &&
  lengthW (indexPart 1) (nth 0) w

theorem baseReady_rep (K:CertificateKernels)(r:Nat):BRep (baseReady K r):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _
        (PCMBooleanComp.boolComp event2 eventPart event2_rep eventPart_rep)
        (PCMBooleanComp.boolComp (conflictCheck K) conflictPart (conflictCheck_rep K) conflictPart_rep))
      (lengthW_rep _ _ (indexPart_rep 0) (ProducerBasic.const_rep _)))
    (lengthW_rep _ _ (indexPart_rep 1) (nth_rep 0))

theorem baseReady_exact (K:CertificateKernels)(r:Nat)(w:Word):
    baseReady K r w=true ↔
      ∃ c:ConflictData,∃ t:Cert,eventPart w=encode [encodeConflict c,encodeCert t] ∧
      verifyConflict c=true ∧ c.r.length=r ∧ c.j.length=(nth 0 w).length :=by
  unfold baseReady
  simp only [Bool.and_eq_true,event2_exact,lengthW_exact,List.length_replicate]
  constructor
  · rintro ⟨⟨⟨⟨c,t,he⟩,hc⟩,hr⟩,hj⟩
    have h0:conflictPart w=encodeConflict c:=by rw [conflictPart,he];exact nth_encode _ _ (by simp)
    have hr0:nth 0 (encodeConflict c)=c.r:=nth_encode _ _ (by simp [encodeConflict])
    have hj0:nth 1 (encodeConflict c)=c.j:=nth_encode _ _ (by simp [encodeConflict])
    exact ⟨c,t,he,by simpa [h0,conflictCheck_encoded] using hc,
      by simpa [indexPart,h0,hr0] using hr,by simpa [indexPart,h0,hj0] using hj⟩
  · rintro ⟨c,t,he,hc,hr,hj⟩
    have h0:conflictPart w=encodeConflict c:=by rw [conflictPart,he];exact nth_encode _ _ (by simp)
    have hr0:nth 0 (encodeConflict c)=c.r:=nth_encode _ _ (by simp [encodeConflict])
    have hj0:nth 1 (encodeConflict c)=c.j:=nth_encode _ _ (by simp [encodeConflict])
    exact ⟨⟨⟨⟨c,t,he⟩,by simpa [h0,conflictCheck_encoded] using hc⟩,
      by simpa [indexPart,h0,hr0] using hr⟩,by simpa [indexPart,h0,hj0] using hj⟩

def firstInput (w:Word):Word:=numericInput (eventPart w)
theorem firstInput_rep:WRep firstInput:=
  PCMWordCompFull.wordComp numericInput eventPart numericInput_rep eventPart_rep

def firstResult (A:FirstAcceptKernel)(w:Word):Word:=A.gate (firstInput w)
theorem firstResult_rep (A:FirstAcceptKernel):WRep (firstResult A):=
  PCMWordCompFull.wordComp A.gate firstInput A.rep firstInput_rep

def firstFlag (A:FirstAcceptKernel)(w:Word):Bool:=eqConst [true] (nth 0 (firstResult A w))
def firstWord (A:FirstAcceptKernel)(w:Word):Word:=nth 1 (firstResult A w)
theorem firstFlag_rep (A:FirstAcceptKernel):BRep (firstFlag A):=
  PCMBooleanComp.boolComp (eqConst [true]) _ (eqConst_rep [true])
    (PCMWordCompFull.wordComp (nth 0) (firstResult A) (nth_rep 0) (firstResult_rep A))
theorem firstWord_rep (A:FirstAcceptKernel):WRep (firstWord A):=
  PCMWordCompFull.wordComp (nth 1) (firstResult A) (nth_rep 1) (firstResult_rep A)

def firstRaw (A:FirstAcceptKernel)(w:Word):Word:=strip (firstWord A w)
theorem firstRaw_rep (A:FirstAcceptKernel):WRep (firstRaw A):=
  PCMWordCompFull.wordComp strip (firstWord A) PCMStrip.strip_rep (firstWord_rep A)

def markedCheck (A:FirstAcceptKernel)(w:Word):Bool:=eqW (fun w=>mark (firstRaw A w)) (firstWord A) w
theorem markedCheck_rep (A:FirstAcceptKernel):BRep (markedCheck A):=
  eqW_rep _ _ (PCMWordCompFull.wordComp mark (firstRaw A) PCMMarker.marker_rep (firstRaw_rep A)) (firstWord_rep A)

def firstReady (A:FirstAcceptKernel)(w:Word):Bool:=firstFlag A w && markedCheck A w
theorem firstReady_rep (A:FirstAcceptKernel):BRep (firstReady A):=
  PCMConjunctionFull.conjunction _ _ (firstFlag_rep A) (markedCheck_rep A)

theorem firstResult_exact (A:FirstAcceptKernel)(w:Word)(c:ConflictData)(t:Cert)
    (he:eventPart w=encode [encodeConflict c,encodeCert t]):
    firstResult A w=optionalOutput (firstAccept (numericCode c.r.length) (PCMBatch.unaryInput c.j.length) t) :=by
  rw [firstResult,firstInput,he,numeric_extract,A.exact_gate]

theorem firstReady_exact (A:FirstAcceptKernel)(w:Word)(c:ConflictData)(t:Cert)
    (he:eventPart w=encode [encodeConflict c,encodeCert t]):
    firstReady A w=true ↔
      firstAccept (numericCode c.r.length) (PCMBatch.unaryInput c.j.length) t=some (mark (firstRaw A w)) :=by
  rw [firstReady,Bool.and_eq_true,firstFlag,markedCheck,eqW_exact,firstWord,firstResult_exact _ _ _ _ he]
  unfold firstRaw firstWord
  rw [firstResult_exact _ _ _ _ he]
  cases h:firstAccept (numericCode c.r.length) (PCMBatch.unaryInput c.j.length) t with
  | none=>
    have h0:nth 0 (optionalOutput none)=[false]:=nth_encode _ _ (by simp)
    simp [h0,eqConst]
  | some out=>
    have h0:nth 0 (optionalOutput (some out))=[true]:=nth_encode _ _ (by simp)
    have h1:nth 1 (optionalOutput (some out))=out:=nth_encode _ _ (by simp)
    simp [h0,h1,eqConst,eq_comm]

theorem firstRaw_exact (A:FirstAcceptKernel)(w:Word)(c:ConflictData)(t:Cert)(raw:Word)
    (he:eventPart w=encode [encodeConflict c,encodeCert t])
    (h:firstAccept (numericCode c.r.length) (PCMBatch.unaryInput c.j.length) t=some (mark raw)):
    firstRaw A w=raw :=by
  have h1:nth 1 (optionalOutput (some (mark raw)))=mark raw:=nth_encode _ _ (by simp)
  simp [firstRaw,firstWord,firstResult_exact _ _ _ _ he,h,h1,strip,unmark_mark]

def ready (K:CertificateKernels)(A:FirstAcceptKernel)(r:Nat)(w:Word):Bool:=
  baseReady K r w && firstReady A w

theorem ready_rep (K:CertificateKernels)(A:FirstAcceptKernel)(r:Nat):BRep (ready K A r):=
  PCMConjunctionFull.conjunction _ _ (baseReady_rep K r) (firstReady_rep A)

theorem ready_exact (K:CertificateKernels)(A:FirstAcceptKernel)(r:Nat)(w:Word):
    ready K A r w=true ↔ numericOption r (nth 0 w).length (eventPart w)=some (wordCode (firstRaw A w)) :=by
  rw [ready,Bool.and_eq_true,baseReady_exact,numericOption_iff]
  constructor
  · rintro ⟨⟨c,t,he,hc,hr,hj⟩,hf⟩
    have ha:=(firstReady_exact A w c t he).mp hf
    refine ⟨c,t,he,hc,hr,hj,(numericCert_marked_iff _ _ _ _).mpr ⟨_,?_,rfl⟩⟩
    simpa [hr,hj] using ha
  · rintro ⟨c,t,he,hc,hr,hj,hn⟩
    refine ⟨⟨c,t,he,hc,hr,hj⟩,?_⟩
    obtain ⟨raw,ha,hs⟩:=(numericCert_marked_iff _ _ _ _).mp hn
    have ha':firstAccept (numericCode c.r.length) (PCMBatch.unaryInput c.j.length) t=some (mark raw):=by simpa [hr,hj] using ha
    have hraw:=firstRaw_exact A w c t raw he ha'
    exact (firstReady_exact A w c t he).mpr (by rw [hraw];exact ha')

def successResult (A:FirstAcceptKernel):Word→Word:=
  PCMClockIndexed.fields [fun _=>[true],firstRaw A]
theorem successResult_rep (A:FirstAcceptKernel):WRep (successResult A):=by
  apply fields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact ProducerBasic.const_rep _
  · exact firstRaw_rep A

def numericGate (K:CertificateKernels)(A:FirstAcceptKernel)(r:Nat)(w:Word):Word:=
  if ready K A r w then successResult A w else result none

theorem numericGate_rep (K:CertificateKernels)(A:FirstAcceptKernel)(r:Nat):WRep (numericGate K A r):=
  PCMConditionalWord.ifWord_rep _ _ _ (ready_rep K A r) (successResult_rep A) (ProducerBasic.const_rep _)

theorem numericGate_exact (K:CertificateKernels)(A:FirstAcceptKernel)(r:Nat)(w:Word):
    numericGate K A r w=numericCandidate r w :=by
  cases h:numericOption r (nth 0 w).length (eventPart w) with
  | none=>
    have hn:ready K A r w=false:=by
      cases hh:ready K A r w with
      | false=>rfl
      | true=>have hz:=(ready_exact K A r w).mp hh;rw [h] at hz;contradiction
    rw [numericGate,if_neg (by simp [hn]),numericCandidate]
    change result none=result (numericOption r (nth 0 w).length (eventPart w))
    rw [h]
  | some B=>
    obtain ⟨c,t,he,hc,hr,hj,hn⟩:=(numericOption_iff _ _ _ _).mp h
    obtain ⟨raw,ha,hB⟩:=(numericCert_marked_iff _ _ _ _).mp hn
    have ha':firstAccept (numericCode c.r.length) (PCMBatch.unaryInput c.j.length) t=some (mark raw):=by simpa [hr,hj] using ha
    have hraw:=firstRaw_exact A w c t raw he ha'
    have hword:wordCode (firstRaw A w)=B:=by rw [hraw,hB]
    have hready:ready K A r w=true:=(ready_exact K A r w).mpr (by rwa [hword])
    rw [numericGate,if_pos hready,numericCandidate]
    change successResult A w=result (numericOption r (nth 0 w).length (eventPart w))
    rw [h]
    simp [successResult,PCMClockIndexed.fields,result,hraw,←hB,wordAt_complete]

theorem numericCandidate_of_certificates (K:CertificateKernels)(A:FirstAcceptKernel)(r:Nat):WRep (numericCandidate r):=by
  have hp:=numericGate_rep K A r
  rwa [funext (numericGate_exact K A r)] at hp

#print axioms baseReady_rep
#print axioms baseReady_exact
#print axioms firstResult_exact
#print axioms firstReady_rep
#print axioms firstReady_exact
#print axioms firstRaw_exact
#print axioms ready_exact
#print axioms numericGate_rep
#print axioms numericGate_exact
#print axioms numericCandidate_of_certificates
end ATG.PaperII.PCMNumericCandidate
