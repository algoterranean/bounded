import PaperIIControllerRelocateRow
import PaperIIPCMCodeTable
import PaperIIPCMIndexFull
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerRelocateBlock
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PCMRecordHeadStep PCMRecordLocal PCMRecordCanonical PCMCodeShape
open PCMPermitTableAlgebra ConePack Loader
open CanonicalClockNative (U)
open ControllerRelocateRow (mappedDest)
noncomputable section

def input (C:Code) (Q o yes no:Nat):Word:=
  encode [markedCode .decision C,U Q,U o,U yes,U no]

theorem qWord_exact (C:Code) (hc:Legal .decision C):
    qWord (markedCode .decision C)=U C.q :=by
  obtain ⟨D,hE,hq,hD,hR,hall⟩:=parseMarked_exact (serialize_exact .decision C hc)
  have hsc:0<scans .decision:=by decide
  have hrw:0<rowWidth .decision C.q:=by unfold rowWidth width;omega
  have hCap:C.q≤D.length:=by rw [hD];exact (Nat.le_mul_of_pos_right _ hsc).trans (Nat.le_mul_of_pos_right _ hrw)
  rw [hE]
  simpa [U,List.append_assoc] using qWord_literal C.q D hCap

def inputCode : Word→Word:=nth 0
def inputBound (w:Word):Word:=PCMCodeParse.rowBound .decision (inputCode w)
theorem inputBound_rep:WRep inputBound:=wordComp (PCMCodeParse.rowBound .decision) inputCode (PCMCodeParse.rowBound_rep .decision) (nth_rep 0)

theorem inputBound_exact (C:Code) (Q o yes no:Nat) (hc:Legal .decision C):
    (inputBound (input C Q o yes no)).length+1=C.rows.length :=by
  unfold inputBound inputCode
  rw [show nth 0 (input C Q o yes no)=markedCode .decision C from nth_encode _ _ (by simp)]
  have he:=(dimensions .decision (markedCode .decision C)).2.2.1
  rw [qWord_exact C hc] at he
  simp only [U,List.length_replicate] at he
  rw [PCMCodeParse.rowBound,PCMRecordHeadStep.predWord_tail,List.length_tail,he,hc.2.1]
  have h:=hc.1
  have hsc:0<scans .decision:=by decide
  have hp:=Nat.mul_pos h hsc
  omega

def reqCode (w:Word):Word:=nth 0 (right w)
theorem reqCode_rep:WRep reqCode:=wordComp (nth 0) right (nth_rep 0) PCMRight.right_rep
def reqQ (w:Word):Word:=qWord (reqCode w)
theorem reqQ_rep:WRep reqQ:=wordComp qWord reqCode qWord_rep reqCode_rep
def reqField (j:Nat) (w:Word):Word:=nth j (right w)
theorem reqField_rep (j:Nat):WRep (reqField j):=wordComp (nth j) right (nth_rep j) PCMRight.right_rep
def reqRows (w:Word):Word:=PCMCodeTable.rows .decision (reqCode w)
theorem reqRows_rep:WRep reqRows:=wordComp (PCMCodeTable.rows .decision) reqCode (PCMCodeTable.rows_rep .decision) reqCode_rep
def reqRow (w:Word):Word:=PCMIndexFull.lookup (pairRaw (left w) (reqRows w))
theorem reqRow_rep:WRep reqRow:=wordComp PCMIndexFull.lookup (fun w=>pairRaw (left w) (reqRows w)) PCMIndexFull.lookup_rep
  (PCMPairFull.pair left reqRows PCMLeft.left_rep reqRows_rep)

def localInput:Word→Word:=packFields [reqQ,reqField 1,reqField 2,reqField 3,reqField 4,reqRow]
theorem localInput_rep:WRep localInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact reqQ_rep
  · exact reqField_rep _
  · exact reqField_rep _
  · exact reqField_rep _
  · exact reqField_rep _
  · exact reqRow_rep

def emitRow (w:Word):Word:=ControllerRelocateRow.relocateRow (localInput w)
theorem emitRow_rep:WRep emitRow:=wordComp ControllerRelocateRow.relocateRow localInput ControllerRelocateRow.relocateRow_rep localInput_rep
def block (w:Word):Word:=PCMFlattenFull.flatten (tableOf emitRow inputBound id w)
theorem block_rep:WRep block:=wordComp PCMFlattenFull.flatten (tableOf emitRow inputBound id) PCMFlattenFull.flatten_rep
  (tableOf_rep PCMPermitTableFull.table _ _ _ emitRow_rep inputBound_rep PCMIdentity.identity_rep)

def mapRow (q o yes no:Nat) (r:Row):Row:=⟨mappedDest q o yes no r.dest,r.actions⟩

theorem localInput_exact (C:Code) (Q o yes no i:Nat) (hc:Legal .decision C) (hi:i<C.rows.length):
    localInput (pairRaw (U i) (input C Q o yes no))=
      ControllerRelocateRow.input C.q Q o yes no C.rows[i] :=by
  let w:=pairRaw (U i) (input C Q o yes no)
  have hCode:reqCode w=markedCode .decision C:=by unfold reqCode w;rw [right_pair];exact nth_encode _ _ (by simp)
  have hQ:reqQ w=U C.q:=by rw [reqQ,hCode,qWord_exact _ hc]
  have h1:reqField 1 w=U Q:=by unfold reqField w;rw [right_pair];exact nth_encode _ _ (by simp)
  have h2:reqField 2 w=U o:=by unfold reqField w;rw [right_pair];exact nth_encode _ _ (by simp)
  have h3:reqField 3 w=U yes:=by unfold reqField w;rw [right_pair];exact nth_encode _ _ (by simp)
  have h4:reqField 4 w=U no:=by unfold reqField w;rw [right_pair];exact nth_encode _ _ (by simp)
  have hR:reqRow w=codeRecord C.q C.rows[i]:=by
    rw [reqRow,reqRows,hCode,PCMCodeTable.rows_exact _ _ _ (serialize_exact _ _ hc)]
    change PCMIndexFull.lookup (pairRaw (left (pairRaw (U i) (input C Q o yes no))) _)=_
    rw [left_pair,PCMIndexFull.lookup_encoded]
    simp [U,List.getElem?_map,List.getElem?_eq_getElem hi]
  unfold localInput packFields ControllerRelocateRow.input
  change (encode ([reqQ,reqField 1,reqField 2,reqField 3,reqField 4,reqRow].map (fun f=>f w)))=_
  simp only [List.map_cons,List.map_nil,hQ,h1,h2,h3,h4,hR]

/-- Actual bounded block emission emits precisely original row order,
each relocated in the new code width, no extra or missing rows. -/
theorem block_exact (C:Code) (Q o yes no:Nat) (hc:Legal .decision C)
    (hDest:∀ r∈C.rows,mappedDest C.q o yes no r.dest≤Q+1):
    block (input C Q o yes no)=bodyBits .decision Q (C.rows.map (mapRow C.q o yes no)) :=by
  rw [block,tableOf_exact,inputBound_exact _ _ _ _ _ hc,PCMFlattenFull.flatten_encoded]
  unfold bodyBits blocks
  apply congrArg List.flatten
  simp only [List.map_map]
  apply List.ext_getElem
  · simp
  · intro i hi h'
    rw [List.getElem_map,List.getElem_range,List.getElem_map]
    have hi':i<C.rows.length:=by simpa using hi
    have hRow:rowOK .decision C.q C.rows[i]=true:=hc.2.2 _ (List.getElem_mem hi')
    have hOld:C.rows[i].dest≤C.q+1:=(rowOK_iff _ _ _).mp hRow |>.1
    change emitRow (pairRaw (U i) (input C Q o yes no))=rowBits .decision Q (mapRow C.q o yes no C.rows[i])
    rw [emitRow,localInput_exact _ _ _ _ _ _ hc hi',ControllerRelocateRow.relocateRow_exact _ _ _ _ _ _ hOld
      (hDest _ (List.getElem_mem hi'))]
    rfl

#print axioms qWord_exact
#print axioms inputBound_exact
#print axioms emitRow_rep
#print axioms block_rep
#print axioms localInput_exact
#print axioms block_exact
end
end ATG.PaperII.ControllerRelocateBlock
