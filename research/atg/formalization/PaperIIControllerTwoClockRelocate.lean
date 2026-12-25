import PaperIIControllerWordOps
import PaperIIControllerStripEmit
import PaperIIControllerRelocateBlock
import PaperIIPCMTwoClockWrapper

/-! Literal two-tape phase-row relocation for the original clock
wrapper. The source scanned work order is swapped if and only if M=true, exactly
as PCMTwoClockWrapper.phase defines.
No source clock is run by this compiler. -/
set_option maxHeartbeats 500000
namespace ATG.PaperII.ControllerTwoClockRelocate
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps PCMRecordHeadStep ConePack
open CanonicalClockNative (U)
open ControllerStripNative (flattenFields flattenFields_rep flattenFields_exact)

def input (D:Code)(Q o s a w v:Nat)(M:Bool):Word:=
  encode [markedCode .decision D,U Q,U o,U s,U a,U w,U v,U (if M then 1 else 0)]
def oldQ:WF:=fun w=>PCMCodeShape.qWord (nth 0 w)
theorem oldQ_rep:WRep oldQ:=wordComp PCMCodeShape.qWord (nth 0) PCMCodeShape.qWord_rep (nth_rep 0)
def swapTest:Word→Bool:=eq (nth 7) (num 1)
theorem swapTest_rep:BRep swapTest:=eq_rep _ _ (nth_rep 7) (num_rep 1)
def firstWork:WF:=sel swapTest (nth 6) (nth 5)
theorem firstWork_rep:WRep firstWork:=sel_rep _ _ _ swapTest_rep (nth_rep 6) (nth_rep 5)
def secondWork:WF:=sel swapTest (nth 5) (nth 6)
theorem secondWork_rep:WRep secondWork:=sel_rep _ _ _ swapTest_rep (nth_rep 5) (nth_rep 6)
def index:WF:=plus (plus (plus (times (nth 3) (num 972)) (times (nth 4) (num 243)))
  (times firstWork (num 81))) (times secondWork (num 27))
theorem index_rep:WRep index:=plus_rep _ _ (plus_rep _ _ (plus_rep _ _
  (times_rep _ _ (nth_rep _) (num_rep _)) (times_rep _ _ (nth_rep _) (num_rep _)))
  (times_rep _ _ firstWork_rep (num_rep _))) (times_rep _ _ secondWork_rep (num_rep _))
def oldRow:WF:=fun w=>PCMCodeRows.rowRecord .decision (pairRaw (index w) (nth 0 w))
theorem oldRow_rep:WRep oldRow:=wordComp (PCMCodeRows.rowRecord .decision) (fun w=>pairRaw (index w) (nth 0 w)) (PCMCodeRows.rowRecord_rep .decision)
  (PCMPairFull.pair _ _ index_rep (nth_rep 0))
def act (i:Nat):WF:=fun w=>nth i (oldRow w)
theorem act_rep (i:Nat):WRep (act i):=wordComp (nth i) oldRow (nth_rep i) oldRow_rep
def swapped:Word→Bool:=eq (nth 7) (num 1)
theorem swapped_rep:BRep swapped:=eq_rep _ _ (nth_rep 7) (num_rep 1)
def choose (i j:Nat):WF:=sel swapped (act j) (act i)
theorem choose_rep (i j:Nat):WRep (choose i j):=sel_rep _ _ _ swapped_rep (act_rep j) (act_rep i)
def dest:WF:=plus (nth 2) (readDest oldQ oldRow)
theorem dest_rep:WRep dest:=plus_rep _ _ (nth_rep 2) (readDest_rep _ _ oldQ_rep oldRow_rep)
def destBits:WF:=binary dest (widthOf (nth 1))
theorem destBits_rep:WRep destBits:=binary_rep _ _ dest_rep (widthOf_rep _ (nth_rep 1))
def emit:WF:=flattenFields [destBits,choose 1 2,choose 2 1,act 3,act 4,act 5,
  act 6,choose 7 8,choose 8 7,act 9,act 10,act 11]
theorem emit_rep:WRep emit:=by
  apply flattenFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact destBits_rep
  · exact choose_rep _ _
  · exact choose_rep _ _
  · exact act_rep _
  · exact act_rep _
  · exact act_rep _
  · exact act_rep _
  · exact choose_rep _ _
  · exact choose_rep _ _
  · exact act_rep _
  · exact act_rep _
  · exact act_rep _

theorem fields_exact (D:Code)(Q o s a w v:Nat)(M:Bool):
    nth 0 (input D Q o s a w v M)=markedCode .decision D∧nth 1 (input D Q o s a w v M)=U Q∧
    nth 2 (input D Q o s a w v M)=U o∧nth 3 (input D Q o s a w v M)=U s∧
    nth 4 (input D Q o s a w v M)=U a∧nth 5 (input D Q o s a w v M)=U w∧
    nth 6 (input D Q o s a w v M)=U v∧nth 7 (input D Q o s a w v M)=U (if M then 1 else 0):=
  ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),
   nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩
theorem index_exact (D:Code)(Q o s a w v:Nat)(M:Bool):
    index (input D Q o s a w v M)=U (s*972+a*243+(if M then v else w)*81+(if M then w else v)*27):=by
  obtain ⟨_,_,_,hS,hA,hW,hV,hM⟩:=fields_exact D Q o s a w v M
  have hs:swapTest (input D Q o s a w v M)=M:=by
    unfold swapTest eq PCMRecordHeadStep.eqW eqPair
    rw [left_pair,right_pair,hM];unfold num;cases M <;> decide
  have h1:firstWork (input D Q o s a w v M)=U (if M then v else w):=by
    unfold firstWork sel;rw [hs,hW,hV];cases M <;> rfl
  have h2:secondWork (input D Q o s a w v M)=U (if M then w else v):=by
    unfold secondWork sel;rw [hs,hW,hV];cases M <;> rfl
  simp only [index,plus,times_U,hS,hA,h1,h2,num,U,List.length_replicate,←List.replicate_add]

theorem oldRow_exact (P:PCMDecisionTwin.Spec)(Q o s a w v:Nat)(M:Bool)
    (hs:s<P.q)(ha:a<4)(hw:w<3)(hv:v<3):
    oldRow (input (PCMDecisionTwin.code P) Q o s a w v M)=
      PCMRecordCanonical.codeRecord P.q (PCMDecisionTwin.row P s a (if M then v else w) (if M then w else v)):=by
  let C:=PCMDecisionTwin.code P
  let i:=s*972+a*243+(if M then v else w)*81+(if M then w else v)*27
  have hW:(if M then v else w)<3:=by cases M <;> simp_all
  have hV:(if M then w else v)<3:=by cases M <;> simp_all
  have hc:=PCMDecisionTwin.code_legal P
  have hi:i<C.q*scans .decision:=by rw [decision_scans];change i<P.q*972;dsimp [i];omega
  obtain ⟨D,hE,hq,hD,hrows,_⟩:=parseMarked_exact (serialize_exact .decision C hc)
  have hcap:C.q≤D.length:=by
    rw [hD];exact (Nat.le_mul_of_pos_right _ (by decide:0<scans .decision)).trans
      (Nat.le_mul_of_pos_right _ (by unfold rowWidth width;omega))
  have hE':markedCode .decision C=mark (U C.q++[false]++D):=by
    simpa [U,List.append_assoc] using hE
  rw [oldRow,index_exact,(fields_exact C Q o s a w v M).1,hE']
  change PCMCodeRows.rowRecord .decision (PCMCodeRows.input C.q D i)=_
  rw [PCMCodeTable.code_row_literal _ _ _ _ hcap hD hi]
  have hri:(bodyRows .decision C.q D).getD i (defaultRow C.q)=rowFrom .decision C.q D i:=by
    have hi':i<(List.range (C.q*scans .decision)).length:=by simpa using hi
    simp [bodyRows,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
  rw [←hri,←hrows]
  change PCMRecordCanonical.codeRecord P.q (C.rows.getD i (defaultRow C.q))=_
  have hi':i<P.q*972:=by simpa [decision_scans,C,PCMDecisionTwin.code] using hi
  have hRow:C.rows.getD i (defaultRow C.q)=PCMDecisionTwin.row P s a (if M then v else w) (if M then w else v):=by
    simp [C,PCMDecisionTwin.code,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi',
      show i/972=s by dsimp [i];omega,show i%972/243=a by dsimp [i];omega,
      show i%243/81=(if M then v else w) by dsimp [i];omega,show i%81/27=(if M then w else v) by dsimp [i];omega]
  rw [hRow]

theorem emit_exact (P:PCMDecisionTwin.Spec)(Q o s a w v:Nat)(M:Bool)
    (hs:s<P.q)(ha:a<4)(hw:w<3)(hv:v<3)(hQ:o+P.q≤Q):
    emit (input (PCMDecisionTwin.code P) Q o s a w v M)=
      rowBits .decision Q
        (let r:=PCMTwoClockWrapper.phase M P o s a w v
         ⟨r.dest,[r.write,r.write2,0,0,0,r.inputMove,r.workMove,r.workMove2,1,1,1]⟩):=by
  let C:=PCMDecisionTwin.code P
  let z:=input C Q o s a w v M
  let W:=if M then v else w
  let V:=if M then w else v
  let r:=PCMTwoClockWrapper.phase M P o s a w v
  let r0:=P.action s a W V
  let R:=PCMDecisionTwin.row P s a W V
  have hW:W<3:=by dsimp [W];cases M <;> simp_all
  have hV:V<3:=by dsimp [V];cases M <;> simp_all
  have hR:oldRow z=PCMRecordCanonical.codeRecord P.q R:=oldRow_exact _ _ _ _ _ _ _ _ hs ha hw hv
  obtain ⟨hC,hQ1,hO,_,_,_,_,hM⟩:=fields_exact C Q o s a w v M
  change nth 0 z=markedCode .decision C at hC
  change nth 1 z=U Q at hQ1
  change nth 2 z=U o at hO
  change nth 7 z=U (if M then 1 else 0) at hM
  have hOldQ:oldQ z=U P.q:=by
    rw [oldQ,hC]
    exact ControllerRelocateBlock.qWord_exact _ (PCMDecisionTwin.code_legal P)
  have hD:R.dest≤P.q+1:=(P.legal s a W V hs ha hW hV).1
  have hDest:dest z=U (o+r0.dest):=by
    rw [dest,plus,hO,readDest_exact _ _ _ _ _ hOldQ hR hD]
    exact (List.replicate_add _ _ _).symm
  have hWidth:(widthOf (nth 1) z).length=width Q:=by rw [widthOf_len,hQ1];simp [U]
  have hDB:destBits z=beBits (width Q) (o+r0.dest):=by
    rw [destBits,binary_exact _ _ _ (by
      rw [hDest,hWidth];simp only [U,List.length_replicate];apply Nat.lt_of_le_of_lt _ (width_bound Q)
      change r0.dest≤P.q+1 at hD;omega),hDest,hWidth]
    simp [U]
  have hAct (i:Nat)(hi:i<11):act (i+1) z=beBits 2 (R.actions.getD i 0):=by
    rw [act,hR,PCMRecordCanonical.action_nth _ _ _ hi]
  have hS:swapped z=M:=by
    unfold swapped eq PCMRecordHeadStep.eqW eqPair
    rw [left_pair,right_pair,hM];unfold num;cases M <;> decide
  have hChoose (i j:Nat):choose i j z=(if M then act j z else act i z):=by
    unfold choose sel;rw [hS]
  change emit z=rowBits .decision Q ⟨r.dest,[r.write,r.write2,0,0,0,r.inputMove,r.workMove,r.workMove2,1,1,1]⟩
  rw [emit,flattenFields_exact]
  simp only [List.map_cons,List.map_nil,hDB,hChoose,hAct 0 (by decide),hAct 1 (by decide),hAct 2 (by decide),
     hAct 3 (by decide),hAct 4 (by decide),hAct 5 (by decide),hAct 6 (by decide),
     hAct 7 (by decide),hAct 8 (by decide),hAct 9 (by decide),hAct 10 (by decide)]
  cases M <;> rfl

#print axioms emit_rep
#print axioms fields_exact
#print axioms index_exact
#print axioms oldRow_exact
#print axioms emit_exact
end ATG.PaperII.ControllerTwoClockRelocate
