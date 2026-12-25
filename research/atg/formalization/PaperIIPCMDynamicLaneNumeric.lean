import PaperIIPCMNativeComplete

/-! Actual dynamic ordinal compilation for the two local event gates.
Input is the real length-delimited pair (ordinal word, old local
candidate input). All prior supplied history verification remains
unchanged. Only the previous hardcoded ordinal length is replaced
by its genuine input field. The compiled routine is one fixed
ordinary machine across *all* r, not a family chosen noncomputably. -/
namespace ATG.PaperII.PCMDynamicLaneCandidates
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordTapeStep PCMRecordHeadStep
open PCMRecordCompose PCMConflictCandidate PCMConflictVerifier PCMEventFrontCore PCMEventDiscovery
open PCMEventAnswer PCMNumericCandidate PCMNativeComplete PCMNumericEventSemantics
set_option maxHeartbeats 400000

def onOld (f:Word→Word)(w:Word):Word:=f (right w)
theorem onOld_rep (f:Word→Word)(hf:WRep f):WRep (onOld f):=
  PCMWordCompFull.wordComp f right hf PCMRight.right_rep

def onOldBool (f:Word→Bool)(w:Word):Bool:=f (right w)
theorem onOldBool_rep (f:Word→Bool)(hf:BRep f):BRep (onOldBool f):=
  PCMBooleanComp.boolComp f right hf PCMRight.right_rep

theorem dyn_length (f:Word→Word)(w:Word):
    lengthW (onOld f) left w=lengthW f (fun _=>List.replicate (left w).length true) (right w) := by
  apply Bool.eq_iff_iff.mpr
  rw [lengthW_exact,lengthW_exact]
  simp [onOld]

def numericBase (K:CertificateKernels)(w:Word):Bool:=
  event2 (eventPart (right w)) && conflictCheck K (conflictPart (right w)) &&
  lengthW (onOld (indexPart 0)) left w &&
  lengthW (indexPart 1) (nth 0) (right w)

theorem numericBase_rep (K:CertificateKernels):BRep (numericBase K):=by
  let a:=fun w=>event2 (eventPart (right w))
  let b:=fun w=>conflictCheck K (conflictPart (right w))
  let c:=fun w=>lengthW (onOld (indexPart 0)) left w
  let d:=fun w=>lengthW (indexPart 1) (nth 0) (right w)
  have ha:BRep a:=onOldBool_rep (fun w=>event2 (eventPart w))
    (PCMBooleanComp.boolComp event2 eventPart event2_rep eventPart_rep)
  have hb:BRep b:=onOldBool_rep (fun w=>conflictCheck K (conflictPart w))
    (PCMBooleanComp.boolComp (conflictCheck K) conflictPart (conflictCheck_rep K) conflictPart_rep)
  have hc:BRep c:=lengthW_rep (onOld (indexPart 0)) left (onOld_rep _ (indexPart_rep 0)) PCMLeft.left_rep
  have hd:BRep d:=onOldBool_rep (lengthW (indexPart 1) (nth 0)) (lengthW_rep _ _ (indexPart_rep 1) (nth_rep 0))
  have hab:=PCMConjunctionFull.conjunction a b ha hb
  have habc:=PCMConjunctionFull.conjunction (fun w=>a w && b w) c hab hc
  exact PCMConjunctionFull.conjunction (fun w=>a w && b w && c w) d habc hd

theorem numericBase_exact (K:CertificateKernels)(w:Word):
    numericBase K w=baseReady K (left w).length (right w) := by
  rw [numericBase,dyn_length]
  rfl

def numericReady (K:CertificateKernels)(A:FirstAcceptKernel)(w:Word):Bool:=
  numericBase K w && firstReady A (right w)

theorem numericReady_rep (K:CertificateKernels)(A:FirstAcceptKernel):BRep (numericReady K A):=
  PCMConjunctionFull.conjunction (numericBase K) (onOldBool (firstReady A)) (numericBase_rep K) (onOldBool_rep (firstReady A) (firstReady_rep A))

theorem numericReady_exact (K:CertificateKernels)(A:FirstAcceptKernel)(w:Word):
    numericReady K A w=ready K A (left w).length (right w) := by
  rw [numericReady,numericBase_exact]
  rfl

def numericGateDyn (K:CertificateKernels)(A:FirstAcceptKernel)(w:Word):Word:=
  if numericReady K A w then successResult A (right w) else result none

theorem numericGateDyn_rep (K:CertificateKernels)(A:FirstAcceptKernel):WRep (numericGateDyn K A):=
  PCMConditionalWord.ifWord_rep _ _ _ (numericReady_rep K A)
    (onOld_rep _ (successResult_rep A)) (ProducerBasic.const_rep _)

theorem numericGateDyn_exact (K:CertificateKernels)(A:FirstAcceptKernel)(w:Word):
    numericGateDyn K A w=numericCandidate (left w).length (right w) := by
  rw [numericGateDyn,numericReady_exact,←numericGate_exact K A]
  rfl

theorem dynamicNumeric:WRep (fun w=>numericCandidate (left w).length (right w)):=by
  rw [←funext (numericGateDyn_exact certificates numericKernel)]
  exact numericGateDyn_rep certificates numericKernel

#print axioms onOld_rep
#print axioms onOldBool_rep
#print axioms dyn_length
#print axioms numericBase_rep
#print axioms numericBase_exact
#print axioms numericReady_rep
#print axioms numericReady_exact
#print axioms numericGateDyn_rep
#print axioms numericGateDyn_exact
#print axioms dynamicNumeric
end ATG.PaperII.PCMDynamicLaneCandidates
