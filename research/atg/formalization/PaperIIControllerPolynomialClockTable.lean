import PaperIIControllerPolynomialClockRows
import PaperIIControllerStripEmit
import PaperIIPCMTwoClockWrapper

/-! Emit the genuine literal clock row at the containing decision
controller's actual width. Handles arbitrary unary clock degree. -/
set_option maxHeartbeats 400000
namespace ATG.PaperII.ControllerPolynomialClockTable
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerUnaryDivision PCMRecordHeadStep ConePack
open CanonicalClockNative (U)
open ControllerStripNative (flattenFields flattenFields_rep flattenFields_exact)
open ControllerPolynomialClockRows

/-- Input contains containing machine's q and original timer's four
scanned symbols (wrapper callers may swap the two scanned work trits). -/
def input (Q s a w v:Nat):Word:=encode [U Q,U s,U a,U w,U v]

def arg:WF:=packFields [nth 1,nth 2,nth 3,nth 4]
theorem arg_rep:WRep arg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;> exact nth_rep _
def record:WF:=fun w=>ControllerPolynomialClockRows.action (arg w)
theorem record_rep:WRep record:=wordComp ControllerPolynomialClockRows.action arg ControllerPolynomialClockRows.action_rep arg_rep
def actField (i:Nat):WF:=fun w=>nth i (record w)
theorem actField_rep (i:Nat):WRep (actField i):=wordComp (nth i) record (nth_rep i) record_rep
def destBits:WF:=binary (actField 0) (widthOf (nth 0))
theorem destBits_rep:WRep destBits:=binary_rep _ _ (actField_rep _) (widthOf_rep _ (nth_rep 0))
def actionBits (i:Nat):WF:=binary (actField i) (num 2)
theorem actionBits_rep (i:Nat):WRep (actionBits i):=binary_rep _ _ (actField_rep _) (num_rep _)
def value (i:Nat):WF:=fun _=>beBits 2 i
theorem value_rep (i:Nat):WRep (value i):=ProducerBasic.const_rep _
def emit:WF:=flattenFields [destBits,actionBits 2,actionBits 4,value 0,value 0,value 0,
  actionBits 1,actionBits 3,actionBits 5,value 1,value 1,value 1]
theorem emit_rep:WRep emit:=by
  apply flattenFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact destBits_rep
  · exact actionBits_rep 2
  · exact actionBits_rep 4
  · exact value_rep 0
  · exact value_rep 0
  · exact value_rep 0
  · exact actionBits_rep 1
  · exact actionBits_rep 3
  · exact actionBits_rep 5
  · exact value_rep 1
  · exact value_rep 1
  · exact value_rep 1

theorem fields_exact (Q s a w v:Nat):
    nth 0 (input Q s a w v)=U Q∧nth 1 (input Q s a w v)=U s∧
    nth 2 (input Q s a w v)=U a∧nth 3 (input Q s a w v)=U w∧nth 4 (input Q s a w v)=U v:=
  ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),
   nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩
theorem record_exact (Q s a w v:Nat):
    record (input Q s a w v)=actWord (PCMPolynomialClock.action s a w v):=by
  obtain ⟨_,hS,hA,hW,hV⟩:=fields_exact Q s a w v
  unfold record arg packFields
  simp only [List.map_cons,List.map_nil,hS,hA,hW,hV]
  exact ControllerPolynomialClockRows.action_exact _ _ _ _
theorem emit_exact (Q s a w v:Nat)
    (hD:(PCMPolynomialClock.action s a w v).dest≤Q+1)
    (hA:PCMPolynomialClock.actionLegal Q (PCMPolynomialClock.action s a w v)):
    emit (input Q s a w v)=rowBits .decision Q
      ⟨(PCMPolynomialClock.action s a w v).dest,
       [(PCMPolynomialClock.action s a w v).write,(PCMPolynomialClock.action s a w v).write2,0,0,0,
        (PCMPolynomialClock.action s a w v).inputMove,(PCMPolynomialClock.action s a w v).workMove,
        (PCMPolynomialClock.action s a w v).workMove2,1,1,1]⟩:=by
  let z:=input Q s a w v
  let r:=PCMPolynomialClock.action s a w v
  have hR:record z=actWord r:=record_exact ..
  have hF0:nth 0 z=U Q:=(fields_exact Q s a w v).1
  have h0:actField 0 z=U r.dest:=by rw [actField,hR];exact nth_encode _ _ (by simp [actWord])
  have h1:actField 1 z=U r.inputMove:=by rw [actField,hR];exact nth_encode _ _ (by simp [actWord])
  have h2:actField 2 z=U r.write:=by rw [actField,hR];exact nth_encode _ _ (by simp [actWord])
  have h3:actField 3 z=U r.workMove:=by rw [actField,hR];exact nth_encode _ _ (by simp [actWord])
  have h4:actField 4 z=U r.write2:=by rw [actField,hR];exact nth_encode _ _ (by simp [actWord])
  have h5:actField 5 z=U r.workMove2:=by rw [actField,hR];exact nth_encode _ _ (by simp [actWord])
  have hWidth:(widthOf (nth 0) z).length=width Q:=by rw [widthOf_len,hF0];simp [U]
  have hDest:destBits z=beBits (width Q) r.dest:=by
    rw [destBits,binary_exact _ _ _ (by rw [hWidth,h0];simp only [U,List.length_replicate];exact hD.trans_lt (width_bound _)),hWidth,h0]
    simp [U]
  have hAct (i n:Nat)(hh:actField i z=U n)(h:n<3):actionBits i z=beBits 2 n:=by
    rw [actionBits,binary_exact _ _ _ (by rw [hh];simp [num,U];omega),hh];simp [num,U]
  obtain ⟨_,ha,hb,hc,hd,he⟩:=hA
  change emit z=rowBits .decision Q ⟨r.dest,[r.write,r.write2,0,0,0,r.inputMove,r.workMove,r.workMove2,1,1,1]⟩
  rw [emit,flattenFields_exact]
  simp only [List.map_cons,List.map_nil,hDest,hAct 1 _ h1 ha,hAct 2 _ h2 hb,
    hAct 3 _ h3 hc,hAct 4 _ h4 hd,hAct 5 _ h5 he,value]
  rfl

/-- The timer segment of the real two-clock wrapper: original action
uses the wrapper's unchanged actual scanned w/v order. -/
theorem timerRow_exact (P:PCMTwoClockWrapper.Source)(d s a w v:Nat)
    (hs:s<PCMTwoClockWrapper.timerEnd d)(ha:a<4)(hw:w<3)(hv:v<3):
    emit (input (PCMTwoClockWrapper.q P d) s a w v)=
      rowBits .decision (PCMTwoClockWrapper.q P d)
        (PCMDecisionTwin.row (PCMTwoClockWrapper.spec P d) s a w v):=by
  have hLeg:PCMPolynomialClock.actionLegal (PCMTwoClockWrapper.q P d)
      (PCMPolynomialClock.action s a w v):=by
    obtain ⟨hD,hI,hW,hM,hV,hN⟩:=(PCMPolynomialClock.spec d).legal s a w v hs ha hw hv
    have hq:PCMTwoClockWrapper.timerEnd d≤PCMTwoClockWrapper.q P d:=by
      unfold PCMTwoClockWrapper.q PCMTwoClockWrapper.simO PCMTwoClockWrapper.backO PCMTwoClockWrapper.initO;omega
    exact ⟨by change (PCMPolynomialClock.action s a w v).dest≤_;change (PCMPolynomialClock.action s a w v).dest≤PCMTwoClockWrapper.timerEnd d+1 at hD;omega,
      hI,hW,hM,hV,hN⟩
  rw [emit_exact _ _ _ _ _ hLeg.1 hLeg]
  simp only [PCMDecisionTwin.row,PCMTwoClockWrapper.spec,PCMTwoClockWrapper.action,if_pos hs,
    PCMTwoClockWrapper.phase,PCMReuseTwin.embed,Bool.false_eq_true,if_false,Nat.zero_add,PCMPolynomialClock.spec]

#print axioms emit_rep
#print axioms fields_exact
#print axioms record_exact
#print axioms emit_exact
#print axioms timerRow_exact
end ATG.PaperII.ControllerPolynomialClockTable
