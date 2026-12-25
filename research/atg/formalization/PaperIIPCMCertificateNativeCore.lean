import PaperIIPCMFullClockNative
import PaperIIPCMCodeParseFull
import PaperIIPCMTraceFinalOutput
import PaperIIPCMGlobalTraceCore
import PaperIIPCMConflictVerifier
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMCertificateNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordLocal ConePack
open PCMRecordHeadStep PCMTraceDims PCMConditionalWord PCMTraceFinalOutput
open PCMTraceFirstState PCMTraceStateAt PCMCodeShape

/-- Input [marked E, marked F, literal encoded certificate]. -/
def codeField : Word→Word:=nth 0
def rawField : Word→Word:=fun w=>strip (nth 1 w)
def timeField : Word→Word:=fun w=>nth 0 (nth 2 w)
def traceField : Word→Word:=fun w=>nth 2 (nth 2 w)

def dataOf:Word→Word:=packFields [fun w=>PCMCodeShape.qWord (codeField w),rawField,unaryOf timeField,traceField,fun _=>[]]
theorem dataOf_rep:WRep dataOf:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact PCMWordCompFull.wordComp PCMCodeShape.qWord codeField PCMCodeShape.qWord_rep (nth_rep 0)
  · exact PCMWordCompFull.wordComp strip (nth 1) PCMStrip.strip_rep (nth_rep 1)
  · exact unaryOf_rep _ (compose_nth_rep _ _)
  · exact compose_nth_rep _ _
  · exact ProducerBasic.const_rep []

def rawInput (E F:Word) (c:PCMNativeCert.Cert):Word:=
  encode [E,F,PCMCheckerWord.encodeCert c]

/-- Convert the supplied exact routine record to actual marked code and
the same physical F, trace certificate. -/
def fromRoutine:Word→Word:=packFields [fun w=>nth 0 (nth 0 w),nth 1,nth 2]
theorem fromRoutine_rep:WRep fromRoutine:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact compose_nth_rep _ _
  · exact nth_rep _
  · exact nth_rep _

def inputOK (k:Kind) (w:Word):Bool:=
  PCMCodeParse.valid k (nth 0 w) && markOK (nth 1 w)
theorem inputOK_rep (k:Kind):BRep (inputOK k):=
  PCMConjunctionFull.conjunction _ _
    (PCMBooleanComp.boolComp _ _ (PCMCodeParseFull.valid_rep k) (nth_rep 0))
    (PCMBooleanComp.boolComp _ _ markOK_rep (nth_rep 1))

def finalAccept (k:Kind) (w:Word):Bool:=
  terminalAt k true (lastInput (dataOf w))
theorem finalAccept_rep (k:Kind):BRep (finalAccept k):=
  PCMBooleanComp.boolComp (terminalAt k true) (fun w=>lastInput (dataOf w)) (terminalAt_rep k true)
    (PCMWordCompFull.wordComp lastInput dataOf lastInput_rep dataOf_rep)

def outputWord : Word→Word :=fun w=>lastPayload (dataOf w)
theorem outputWord_rep:WRep outputWord:=
  PCMWordCompFull.wordComp lastPayload dataOf lastPayload_rep dataOf_rep

def firstAcceptBool (w:Word):Bool:=firstTerminal .search true (dataOf w)
theorem firstAcceptBool_rep:BRep firstAcceptBool:=
  PCMBooleanComp.boolComp (firstTerminal .search true) dataOf (firstTerminal_rep .search true) dataOf_rep

def checkedRoutine (rows:Kind→Word→Bool) (k:Kind) (w:Word):Bool:=
  PCMFullClockAggregate.clockCheck w && rows k (fromRoutine w)
theorem checkedRoutine_rep (rows:Kind→Word→Bool) (h:∀ k,BRep (rows k)) (k:Kind):BRep (checkedRoutine rows k):=
  PCMConjunctionFull.conjunction _ _ PCMFullClockAggregate.clockCheck_native
    (PCMBooleanComp.boolComp (rows k) fromRoutine (h k) fromRoutine_rep)

def decisionGate (rows:Kind→Word→Bool) (w:Word):Bool:=
  inputOK .decision (fromRoutine w) && checkedRoutine rows .decision w && finalAccept .decision (fromRoutine w)
theorem decisionGate_rep (rows:Kind→Word→Bool) (h:∀ k,BRep (rows k)):BRep (decisionGate rows):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMBooleanComp.boolComp _ _ (inputOK_rep .decision) fromRoutine_rep)
      (checkedRoutine_rep rows h .decision))
    (PCMBooleanComp.boolComp _ _ (finalAccept_rep .decision) fromRoutine_rep)

def successRecord (w:Word):Word:=encode [[true],w]
def noneRecord : Word:=encode [[false],[]]

theorem successRecord_rep (f:Word→Word) (hf:WRep f):WRep (fun w=>successRecord (f w)):=by
  change WRep (packFields [fun _=>[true],f])
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact ProducerBasic.const_rep _
  · exact hf

def searchOutput (w:Word):Word:=
  if finalAccept .search (fromRoutine w) then outputWord (fromRoutine w) else []
theorem searchOutput_rep:WRep searchOutput:=
  gate_rep _ _
    (PCMBooleanComp.boolComp _ _ (finalAccept_rep .search) fromRoutine_rep)
    (PCMWordCompFull.wordComp outputWord fromRoutine outputWord_rep fromRoutine_rep)

def searchGate (rows:Kind→Word→Bool) (w:Word):Word:=
  if inputOK .search (fromRoutine w) then
    if checkedRoutine rows .search w then successRecord (searchOutput w) else noneRecord
  else successRecord []
theorem searchGate_rep (rows:Kind→Word→Bool) (h:∀ k,BRep (rows k)):WRep (searchGate rows):=
  ifWord_rep _ _ _
    (PCMBooleanComp.boolComp _ _ (inputOK_rep .search) fromRoutine_rep)
    (ifWord_rep _ _ _ (checkedRoutine_rep rows h .search)
      (successRecord_rep _ searchOutput_rep) (ProducerBasic.const_rep _))
    (ProducerBasic.const_rep _)

def numericGate (rows:Kind→Word→Bool) (w:Word):Word:=
  if rows .search w && PCMCertFront1057.unaryOK (timeField w) && firstAcceptBool w then
    successRecord (outputWord w) else noneRecord
theorem numericGate_rep (rows:Kind→Word→Bool) (h:∀ k,BRep (rows k)):WRep (numericGate rows):=
  ifWord_rep _ _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _ (h .search)
        (PCMBooleanComp.boolComp _ _ PCMCertFront1057.unaryOK_rep (compose_nth_rep _ _)))
      firstAcceptBool_rep)
    (successRecord_rep _ outputWord_rep) (ProducerBasic.const_rep _)

#print axioms dataOf_rep
#print axioms fromRoutine_rep
#print axioms inputOK_rep
#print axioms finalAccept_rep
#print axioms outputWord_rep
#print axioms firstAcceptBool_rep
#print axioms checkedRoutine_rep
#print axioms decisionGate_rep
#print axioms searchGate_rep
#print axioms numericGate_rep
end ATG.PaperII.PCMCertificateNative
