import PaperIIControllerSearchWrapTail1067
import PaperIIControllerRelocateBlock
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ATG.PaperII.ControllerSearchWrapFull1068
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps
open CanonicalClockNative (U)
open ControllerStripNative (flattenFields)
open Loader ConePack PCMPermitTableAlgebra
open PCMSearchWrapper (q spec)
open ControllerSearchWrapLive1067 (rowNative rowNative_rep)
open ControllerSearchWrapTail1067 (tailBits_rep tailBits_exact)

def input (P:PCMDecisionTwin.Spec)(M:Bool):Word:=encode [markedCode .decision (PCMDecisionTwin.code P),[M]]

def oldCode:WF:=nth 0
theorem oldCode_rep:WRep oldCode:=nth_rep _
def oldQ:WF:=fun w=>PCMCodeShape.qWord (oldCode w)
theorem oldQ_rep:WRep oldQ:=wordComp PCMCodeShape.qWord oldCode PCMCodeShape.qWord_rep oldCode_rep
def newQ:WF:=plus oldQ (num 15)
theorem newQ_rep:WRep newQ:=plus_rep _ _ oldQ_rep (num_rep _)
theorem oldCode_exact (P:PCMDecisionTwin.Spec)(M:Bool):oldCode (input P M)=markedCode .decision (PCMDecisionTwin.code P):=
  nth_encode _ _ (by simp)
theorem oldQ_exact (P:PCMDecisionTwin.Spec)(M:Bool):oldQ (input P M)=U P.q:=by
  rw [oldQ,oldCode_exact,ControllerRelocateBlock.qWord_exact _ (PCMDecisionTwin.code_legal P)]
  rfl
theorem newQ_exact (P:PCMDecisionTwin.Spec)(M:Bool):newQ (input P M)=U (q P):=by
  exact plus_U _ _ _ _ _ (oldQ_exact P M) rfl

def context:WF:=right
def rowOldQ:WF:=fun w=>oldQ (right w)
theorem rowOldQ_rep:WRep rowOldQ:=wordComp oldQ right oldQ_rep PCMRight.right_rep
def rowNewQ:WF:=plus rowOldQ (num 15)
theorem rowNewQ_rep:WRep rowNewQ:=plus_rep _ _ rowOldQ_rep (num_rep _)
def rowOldCode:WF:=fun w=>oldCode (right w)
theorem rowOldCode_rep:WRep rowOldCode:=wordComp oldCode right oldCode_rep PCMRight.right_rep
def rowTable:WF:=fun w=>PCMCodeTable.rows .decision (rowOldCode w)
theorem rowTable_rep:WRep rowTable:=wordComp (PCMCodeTable.rows .decision) rowOldCode (PCMCodeTable.rows_rep .decision) rowOldCode_rep
def rowIndex:WF:=times left (num 27)
theorem rowIndex_rep:WRep rowIndex:=times_rep _ _ PCMLeft.left_rep (num_rep _)
def oldRecord:WF:=fun w=>PCMIndexFull.lookup (pairRaw (rowIndex w) (rowTable w))
theorem oldRecord_rep:WRep oldRecord:=wordComp PCMIndexFull.lookup (fun w=>pairRaw (rowIndex w) (rowTable w))
  PCMIndexFull.lookup_rep (PCMPairFull.pair _ _ rowIndex_rep rowTable_rep)

def liveArg:WF:=packFields [rowOldQ,rowNewQ,num 0,rowOldQ,plus rowOldQ (num 1),oldRecord]
theorem liveArg_rep:WRep liveArg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowOldQ_rep
  · exact rowNewQ_rep
  · exact num_rep _
  · exact rowOldQ_rep
  · exact plus_rep _ _ rowOldQ_rep (num_rep _)
  · exact oldRecord_rep

def liveRow:WF:=fun w=>rowNative (liveArg w)
theorem liveRow_rep:WRep liveRow:=wordComp rowNative liveArg rowNative_rep liveArg_rep

theorem source_row (P:PCMDecisionTwin.Spec)(j:Nat)(hj:j<P.q*36):
    (PCMDecisionTwin.code P).rows.getD (j*27) ⟨0,[]⟩=
      PCMDecisionTwin.row P (j/36) (j%36/9) (j%9/3) (j%3):=by
  have hi:j*27<P.q*972:=by omega
  simp only [PCMDecisionTwin.code,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some]
  congr 1 <;> omega

theorem oldRecord_exact (P:PCMDecisionTwin.Spec)(M:Bool)(j:Nat)(hj:j<P.q*36):
    oldRecord (pairRaw (U j) (input P M))=
      PCMRecordCanonical.codeRecord P.q (PCMDecisionTwin.row P (j/36) (j%36/9) (j%9/3) (j%3)):=by
  let w:=pairRaw (U j) (input P M)
  have hI:rowIndex w=U (j*27):=by rw [rowIndex,times_U];simp [w,left_pair,U,num]
  have hR:rowTable w=encode ((PCMDecisionTwin.code P).rows.map (PCMRecordCanonical.codeRecord P.q)):=by
    unfold rowTable rowOldCode w
    rw [right_pair,oldCode_exact,PCMCodeTable.rows_exact _ _ _ (serialize_exact _ _ (PCMDecisionTwin.code_legal P))]
    rfl
  have hi:j*27<(PCMDecisionTwin.code P).rows.length:=by
    simp [PCMDecisionTwin.code];omega
  change PCMIndexFull.lookup (pairRaw (rowIndex w) (rowTable w))=_
  rw [hI,hR,PCMIndexFull.lookup_encoded]
  have hrow:=source_row P j hj
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hrow
  simp only [Option.getD_some] at hrow
  simp [U,List.getElem?_map,List.getElem?_eq_getElem hi,hrow]

theorem liveArg_exact (P:PCMDecisionTwin.Spec)(M:Bool)(j:Nat)(hj:j<P.q*36):
    liveArg (pairRaw (U j) (input P M))=
      ControllerSearchWrapLive1067.input P (j/36) (j%36/9) (j%9/3) (j%3):=by
  let w:=pairRaw (U j) (input P M)
  have hq:rowOldQ w=U P.q:=by
    change oldQ (right (pairRaw (U j) (input P M)))=_
    rw [right_pair,oldQ_exact]
  have hnew:rowNewQ w=U (P.q+15):=plus_U _ _ _ _ _ hq rfl
  have hp:plus rowOldQ (num 1) w=U (P.q+1):=plus_U _ _ _ _ _ hq rfl
  have hR:oldRecord w=PCMRecordCanonical.codeRecord P.q
    (PCMDecisionTwin.row P (j/36) (j%36/9) (j%9/3) (j%3)):=oldRecord_exact P M j hj
  unfold liveArg ControllerSearchWrapLive1067.input ControllerRelocateRow.input packFields
  change encode [rowOldQ w,rowNewQ w,num 0 w,rowOldQ w,plus rowOldQ (num 1) w,oldRecord w]=_
  rw [hq,hnew,hp,hR]
  rfl

theorem liveRow_exact (P:PCMDecisionTwin.Spec)(M:Bool)(j:Nat)(hj:j<P.q*36):
    liveRow (pairRaw (U j) (input P M))=
      rowBits .search (q P) (PCMSearchTwin.row (spec P M) (j/36) (j%36/9) (j%9/3) (j%3)):=by
  rw [liveRow,liveArg_exact P M j hj]
  exact ControllerSearchWrapLive1067.row_exact P M _ _ _ _ (by omega) (by omega) (by omega) (by omega)

def liveBound:WF:=dec (times oldQ (num 36))
theorem liveBound_rep:WRep liveBound:=dec_rep _ (times_rep _ _ oldQ_rep (num_rep _))
theorem liveBound_exact (P:PCMDecisionTwin.Spec)(M:Bool):(liveBound (input P M)).length+1=P.q*36:=by
  rw [liveBound,dec,times_U,oldQ_exact]
  simp only [num,U,List.length_replicate,PCMRecordHeadStep.predWord_unary]
  have hp:=P.pos;omega

def liveBody:WF:=fun w=>PCMFlattenFull.flatten (tableOf liveRow liveBound id w)
theorem liveBody_rep:WRep liveBody:=wordComp PCMFlattenFull.flatten (tableOf liveRow liveBound id)
  PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _ liveRow_rep liveBound_rep PCMIdentity.identity_rep)

theorem liveBody_exact (P:PCMDecisionTwin.Spec)(M:Bool):
    liveBody (input P M)=((List.range (P.q*36)).map (fun j=>
      rowBits .search (q P) (PCMSearchTwin.row (spec P M) (j/36) (j%36/9) (j%9/3) (j%3)))).flatten:=by
  rw [liveBody,tableOf_exact,liveBound_exact,PCMFlattenFull.flatten_encoded]
  simp only [id_eq,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  exact liveRow_exact P M j (List.mem_range.mp hj)

def tailConst (M:Bool):WF:=flattenFields ((List.range 540).map (ControllerSearchWrapTail1067.emit M))
def tailInput (M:Bool):WF:=fun w=>tailConst M (oldQ w)
theorem tailInput_rep (M:Bool):WRep (tailInput M):=
  wordComp (tailConst M) oldQ (tailBits_rep M) oldQ_rep
def orientation:Word→Bool:=eq (nth 1) (fun _=>[true])
theorem orientation_rep:BRep orientation:=eq_rep _ _ (nth_rep 1) (ProducerBasic.const_rep _)
theorem orientation_exact (P:PCMDecisionTwin.Spec)(M:Bool):orientation (input P M)=M:=by
  unfold orientation eq PCMRecordHeadStep.eqW PCMKernelClosure.eqPair
  rw [left_pair,right_pair,show nth 1 (input P M)=[M] from nth_encode _ _ (by simp)]
  cases M<;>rfl

def tailBody:WF:=sel orientation (tailInput true) (tailInput false)
theorem tailBody_rep:WRep tailBody:=sel_rep _ _ _ orientation_rep (tailInput_rep _) (tailInput_rep _)
theorem tailBody_exact (P:PCMDecisionTwin.Spec)(M:Bool):
    tailBody (input P M)=((List.range 540).map (fun j=>rowBits .search (q P)
      (PCMSearchTwin.row (spec P M) (P.q+j/36) (j%36/9) (j%9/3) (j%3)))).flatten:=by
  unfold tailBody sel
  rw [orientation_exact]
  cases M<;>simp only [Bool.false_eq_true,if_false,if_true,tailInput,tailConst,oldQ_exact,tailBits_exact]

def header:WF:=fun w=>newQ w++[false]
theorem header_rep:WRep header:=ProducerClockFields.append_rep _ _ newQ_rep (ProducerBasic.const_rep _)
def body:WF:=fun w=>liveBody w++tailBody w
theorem body_rep:WRep body:=ProducerClockFields.append_rep _ _ liveBody_rep tailBody_rep
def serialize:WF:=fun w=>mark (header w++body w)
theorem serialize_rep:WRep serialize:=wordComp mark (fun w=>header w++body w) PCMMarker.marker_rep
  (ProducerClockFields.append_rep _ _ header_rep body_rep)

theorem body_exact (P:PCMDecisionTwin.Spec)(M:Bool):
    body (input P M)=bodyBits .search (q P) (PCMSearchTwin.code (spec P M)).rows:=by
  rw [body,liveBody_exact,tailBody_exact]
  unfold bodyBits blocks PCMSearchTwin.code
  simp only [List.map_map,Function.comp_def]
  change _=((List.range ((P.q+15)*36)).map (fun j=>
    rowBits .search (q P) (PCMSearchTwin.row (spec P M) (j/36) (j%36/9) (j%9/3) (j%3)))).flatten
  rw [show (P.q+15)*36=P.q*36+540 by omega,List.range_add,List.map_append,List.flatten_append]
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  have h0:(P.q*36+j)/36=P.q+j/36:=by omega
  have h1:(P.q*36+j)%36=j%36:=by omega
  have h2:(P.q*36+j)%9=j%9:=by omega
  have h3:(P.q*36+j)%3=j%3:=by omega
  have h0':(j+P.q*36)/36=P.q+j/36:=by omega
  have h1':(j+P.q*36)%36=j%36:=by omega
  have h2':(j+P.q*36)%9=j%9:=by omega
  have h3':(j+P.q*36)%3=j%3:=by omega
  simp only [h0,h1,h2,h3,h0',h1',h2',h3']

theorem serialize_exact (P:PCMDecisionTwin.Spec)(M:Bool):
    serialize (input P M)=markedCode .search (PCMSearchTwin.code (spec P M)):=by
  rw [serialize,header,newQ_exact,body_exact]
  change mark (U (q P)++[false]++bodyBits .search (q P) (PCMSearchTwin.code (spec P M)).rows)=
    mark (U (q P)++false::bodyBits .search (q P) (PCMSearchTwin.code (spec P M)).rows)
  simp [List.append_assoc]

#print axioms serialize_rep
#print axioms serialize_exact
end ATG.PaperII.ControllerSearchWrapFull1068
