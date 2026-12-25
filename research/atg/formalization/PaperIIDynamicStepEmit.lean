import PaperIIDynamicRowEmit
import PaperIIPCMCodeTable
import PaperIIPCMRecordWireEnvelope
/-! Actual native variable-code single-tick producer. On input
[E, raw F, horizon, encoded old physical fields], compute the original
literal code-row table from E, measure all real old sensors, select the
actual action row, emit the successor fields, and freeze on terminal.
The theorem below supplies the actual native representation of every
finite operation; its exact native chronology is proved separately. -/
set_option maxHeartbeats 400000
namespace ATG.PaperII.DynamicStepEmit
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMRecordMeasuredRule PCMRecordHeadStep PCMRecordLengthOrder
open PCMWordCompFull DynamicRowEmit PCMRecordLocal
open ConePack
noncomputable section

def oldField (j:Nat) (w:Word):Word:=nth j (nth 3 w)
theorem oldField_rep (j:Nat):WRep (oldField j):=compose_nth_rep j 3
def codeTable (w:Word):Word:=PCMCodeTable.rows .decision (nth 0 w)
theorem codeTable_rep:WRep codeTable:=wordComp (PCMCodeTable.rows .decision) (nth 0) (PCMCodeTable.rows_rep .decision) (nth_rep 0)
def oldHead (j:Nat):Word→Word:=oldField (j+2)
def oldTape (j:Nat):Word→Word:=oldField (j+7)

def measurementFns : List (Word→Word):=
  [nth 1,oldField 0,oldField 1,codeTable]++(List.range 5).flatMap (fun i=>[oldHead i,oldTape i])

def measurementInput : Word→Word:=packFields measurementFns
theorem measurementInput_rep:WRep measurementInput:=by
  apply packFields_rep
  intro f hf
  unfold measurementFns at hf
  rw [List.mem_append] at hf
  rcases hf with hf|hf
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact nth_rep 1
    · exact oldField_rep 0
    · exact oldField_rep 1
    · exact codeTable_rep
  · obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl <;> exact oldField_rep _

def selected (w:Word):Word:=measuredRule .decision (measurementInput w)
theorem selected_rep:WRep selected:=wordComp (measuredRule .decision) measurementInput (measuredRule_rep .decision) measurementInput_rep
def dest (w:Word):Word:=nth 0 (selected w)
theorem dest_rep:WRep dest:=wordComp (nth 0) selected (nth_rep 0) selected_rep
def act (j:Nat) (w:Word):Word:=nth (j+1) (selected w)
theorem act_rep (j:Nat):WRep (act j):=wordComp (nth (j+1)) selected (nth_rep (j+1)) selected_rep

def newState (w:Word):Word:=stateEmit (pairRaw (oldField 0 w) (dest w))
theorem newState_rep:WRep newState:=
  wordComp stateEmit _ stateEmit_rep (PCMPairFull.pair _ _ (oldField_rep 0) dest_rep)
def newInput (w:Word):Word:=headMove true (pairRaw (oldField 1 w) (act 5 w))
theorem newInput_rep:WRep newInput:=
  wordComp (headMove true) _ (headMove_rep true) (PCMPairFull.pair _ _ (oldField_rep 1) (act_rep 5))
def newHead (i:Nat) (w:Word):Word:=headMove false (pairRaw (oldHead i w) (act (6+i) w))
theorem newHead_rep (i:Nat):WRep (newHead i):=
  wordComp (headMove false) _ (headMove_rep false) (PCMPairFull.pair _ _ (oldField_rep _) (act_rep _))
def writeRecord (i:Nat):Word→Word:=packFields [oldHead i,oldTape i,act i]
theorem writeRecord_rep (i:Nat):WRep (writeRecord i):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact oldField_rep _
  · exact oldField_rep _
  · exact act_rep _
def newTape (i:Nat) (w:Word):Word:=tapeWrite (writeRecord i w)
theorem newTape_rep (i:Nat):WRep (newTape i):=wordComp tapeWrite (writeRecord i) tapeWrite_rep (writeRecord_rep i)
def fieldFunctions : List (Word→Word):=
  [newState,newInput]++(List.range 5).map newHead++(List.range 5).map newTape++[fun _=>[],fun _=>[]]

def activeRow : Word→Word:=packFields fieldFunctions
theorem activeRow_rep:WRep activeRow:=by
  apply packFields_rep
  intro f hf
  simp only [fieldFunctions,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hf
  rcases hf with (((rfl|rfl)|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)|(rfl|rfl)
  · exact newState_rep
  · exact newInput_rep
  · exact newHead_rep _
  · exact newTape_rep _
  · exact ProducerBasic.const_rep []
  · exact ProducerBasic.const_rep []

def qWord (w:Word):Word:=predWord (predWord (oldField 0 w))
theorem qWord_rep:WRep qWord:=wordComp predWord _ predWord_rep (wordComp predWord _ predWord_rep (oldField_rep 0))
def stateIndex (w:Word):Word:=List.replicate ((oldField 0 w).findIdx id) true
theorem stateIndex_rep:WRep stateIndex:=wordComp (fun w=>List.replicate (w.findIdx id) true) (oldField 0) PCMRecordHot.hotIndex_rep (oldField_rep 0)
def stateNext (w:Word):Word:=stateIndex w++[true]
theorem stateNext_rep:WRep stateNext:=ProducerClockFields.append_rep _ _ stateIndex_rep (ProducerBasic.const_rep _)
def live (w:Word):Bool:=lenLE stateNext qWord w
theorem live_rep:BRep live:=lenLE_rep _ _ stateNext_rep qWord_rep

def emit (w:Word):Word:=if live w then activeRow w else nth 3 w
theorem emit_rep:WRep emit:=PCMConditionalWord.ifWord_rep _ _ _ live_rep activeRow_rep (nth_rep 3)

#print axioms measurementInput_rep
#print axioms selected_rep
#print axioms newState_rep
#print axioms newHead_rep
#print axioms newTape_rep
#print axioms activeRow_rep
#print axioms emit_rep
end
end ATG.PaperII.DynamicStepEmit
