import FlaggedWire
import StatusSAT
import PaperIIControllerNormalizeTable1067
import PaperIIControllerStageNative
import PaperIIControllerWordOps
/-! Integration source draft. The physical native serializer's components
use already pinned ordinary WRep kernels. Full elaboration requires the
unavailable large Mathlib-backed compiler dependency stack. Do not
count these new WRep declarations as freshly replayed. -/
set_option maxHeartbeats 1800000
namespace ATG.PaperII.FlaggedWRep1325
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps PCMPermitTableAlgebra PCMRecordCanonical ConePack Loader
open CanonicalClockNative (U)
open PhysicalSourceFlag1300
noncomputable section

def oldQ:WF:=PCMCodeShape.qWord
theorem oldQ_rep:WRep oldQ:=PCMCodeShape.qWord_rep
def newQ:WF:=plus oldQ (num 2)
theorem newQ_rep:WRep newQ:=plus_rep _ _ oldQ_rep (num_rep _)
theorem newQ_exact (H:Code) (hH:Legal .search H):
    newQ (markedCode .search H)=U (H.q+2):=
  plus_U _ _ _ _ _ (qSearch_exact H hH) rfl

def reqOld:WF:=fun w=>oldQ (right w)
theorem reqOld_rep:WRep reqOld:=wordComp oldQ right oldQ_rep PCMRight.right_rep
def reqNew:WF:=fun w=>newQ (right w)
theorem reqNew_rep:WRep reqNew:=wordComp newQ right newQ_rep PCMRight.right_rep
def reqRows:WF:=fun w=>PCMCodeTable.rows .search (right w)
theorem reqRows_rep:WRep reqRows:=
  wordComp (PCMCodeTable.rows .search) right (PCMCodeTable.rows_rep .search) PCMRight.right_rep
def reqRow:WF:=fun w=>PCMIndexFull.lookup (pairRaw (left w) (reqRows w))
theorem reqRow_rep:WRep reqRow:=wordComp PCMIndexFull.lookup _
  PCMIndexFull.lookup_rep (PCMPairFull.pair _ _ PCMLeft.left_rep reqRows_rep)
def rowArg:WF:=packFields [reqOld,reqNew,num 0,reqOld,plus reqOld (num 1),reqRow]
theorem rowArg_rep:WRep rowArg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact reqOld_rep
  · exact reqNew_rep
  · exact num_rep _
  · exact reqOld_rep
  · exact plus_rep _ _ reqOld_rep (num_rep _)
  · exact reqRow_rep

def emitOld:WF:=fun w=>ControllerRelocateRow.relocateRow (rowArg w)
theorem emitOld_rep:WRep emitOld:=
  wordComp _ _ ControllerRelocateRow.relocateRow_rep rowArg_rep

theorem rowArg_exact (H:Code) (j:Nat) (hH:Legal .search H) (hj:j<H.rows.length):
    rowArg (pairRaw (U j) (markedCode .search H))=
      ControllerRelocateRow.input H.q (H.q+2) 0 H.q (H.q+1) H.rows[j]:=by
  let w:=pairRaw (U j) (markedCode .search H)
  have hOld:reqOld w=U H.q:=by rw [reqOld,w,right_pair,oldQ,qSearch_exact _ hH]
  have hNew:reqNew w=U (H.q+2):=by rw [reqNew,w,right_pair,newQ_exact _ hH]
  have hP:plus reqOld (num 1) w=U (H.q+1):=plus_U _ _ _ _ _ hOld rfl
  have hRows:reqRows w=encode (H.rows.map (codeRecord H.q)):=by
    rw [reqRows,w,right_pair,PCMCodeTable.rows_exact .search _ _ (serialize_exact _ _ hH)]
  have hR:reqRow w=codeRecord H.q H.rows[j]:=by
    rw [reqRow,hRows,show left w=U j from left_pair _ _,PCMIndexFull.lookup_encoded]
    simp [U,List.getElem?_map,List.getElem?_eq_getElem hj]
  unfold rowArg packFields ControllerRelocateRow.input
  change encode ([reqOld,reqNew,num 0,reqOld,plus reqOld (num 1),reqRow].map (fun f=>f w))=_
  simp only [List.map_cons,List.map_nil,hOld,hNew,hP,hR,num]

theorem dest_identity (q s:Nat):
    ControllerRelocateRow.mappedDest q 0 q (q+1) s=s:=by
  unfold ControllerRelocateRow.mappedDest
  by_cases h:s=q
  · simp [h]
  · by_cases h':s=q+1 <;> simp [h,h']

theorem emitOld_exact (H:Code) (j:Nat) (hH:Legal .search H) (hj:j<H.rows.length):
    emitOld (pairRaw (U j) (markedCode .search H))=rowBits .search (H.q+2) H.rows[j]:=by
  have hd:H.rows[j].dest≤H.q+1:=((rowOK_iff _ _ _).mp
    (hH.2.2 _ (List.getElem_mem hj))).1
  have ht:ControllerRelocateRow.mappedDest H.q 0 H.q (H.q+1) H.rows[j].dest≤(H.q+2)+1:=by
    rw [dest_identity]
    omega
  rw [emitOld,rowArg_exact _ _ hH hj,ControllerRelocateRow.relocateRow_exact _ _ _ _ _ _ hd ht,
    dest_identity]
  cases H.rows[j]
  rfl

def oldBound:WF:=PCMCodeParse.rowBound .search
theorem oldBound_rep:WRep oldBound:=PCMCodeParse.rowBound_rep .search
theorem oldBound_exact (H:Code) (hH:Legal .search H):
    (oldBound (markedCode .search H)).length+1=H.rows.length:=by
  have he:=(PCMCodeShape.dimensions .search (markedCode .search H)).2.2.1
  rw [qSearch_exact _ hH] at he
  simp only [U,List.length_replicate] at he
  rw [oldBound,PCMCodeParse.rowBound,PCMRecordHeadStep.predWord_tail,List.length_tail,he,hH.2.1]
  have hp:=hH.1
  rw [search_scans]
  omega

def oldBody:WF:=fun w=>PCMFlattenFull.flatten (tableOf emitOld oldBound id w)
theorem oldBody_rep:WRep oldBody:=wordComp PCMFlattenFull.flatten _
  PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _ emitOld_rep oldBound_rep PCMIdentity.identity_rep)

theorem oldBody_exact (H:Code) (hH:Legal .search H):
    oldBody (markedCode .search H)=bodyBits .search (H.q+2) H.rows:=by
  rw [oldBody,tableOf_exact,oldBound_exact _ hH,PCMFlattenFull.flatten_encoded]
  unfold bodyBits blocks
  simp only [id_eq]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hj:i<H.rows.length:=by simpa using hi'
    simp only [List.getElem_map,List.getElem_range]
    exact emitOld_exact H i hH hj

def flagDest:WF:=binary newQ (widthOf newQ)
theorem flagDest_rep:WRep flagDest:=binary_rep _ _ newQ_rep (widthOf_rep _ newQ_rep)
theorem flagDest_exact (H:Code) (hH:Legal .search H):
    flagDest (markedCode .search H)=beBits (width (H.q+2)) (H.q+2):=by
  have hw:=widthOf_len newQ (markedCode .search H)
  rw [newQ_exact _ hH] at hw
  simp only [U,List.length_replicate] at hw
  have h:(newQ (markedCode .search H)).length<2^(widthOf newQ (markedCode .search H)).length:=by
    rw [newQ_exact _ hH,hw]
    simp only [U,List.length_replicate]
    exact Nat.lt_trans (by omega) (width_bound (H.q+2))
  rw [flagDest,binary_exact _ _ _ h,hw,newQ_exact _ hH]
  rfl

def tailField (j:Nat) (b:Bool):WF:=
  plus flagDest (fun _=>blocks (beBits 2) (flagRow 0 j b).actions)
theorem tailField_rep (j:Nat) (b:Bool):WRep (tailField j b):=
  plus_rep _ _ flagDest_rep (ProducerBasic.const_rep _)
theorem tailField_exact (H:Code) (j:Nat) (b:Bool) (hH:Legal .search H):
    tailField j b (markedCode .search H)=rowBits .search (H.q+2) (flagRow H.q j b):=by
  rw [tailField,plus,flagDest_exact _ hH]
  rfl

def tailFields:List WF:=
  ((List.range 36).map (fun j=>tailField j true))++
  ((List.range 36).map (fun j=>tailField j false))
def tailBody:WF:=fun w=>PCMFlattenFull.flatten (packFields tailFields w)
theorem tailBody_rep:WRep tailBody:=by
  apply wordComp PCMFlattenFull.flatten _ PCMFlattenFull.flatten_rep
  apply packFields_rep
  intro f hf
  rcases List.mem_append.mp hf with hf|hf <;>
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hf <;> exact tailField_rep _ _

theorem tailBody_exact (H:Code) (hH:Legal .search H):
    tailBody (markedCode .search H)=
      bodyBits .search (H.q+2) (flagBlock H.q true++flagBlock H.q false):=by
  rw [tailBody,packFields,PCMFlattenFull.flatten_encoded]
  simp only [tailFields,bodyBits,blocks,flagBlock,List.map_append,List.map_map,List.flatten_append,Function.comp_def]
  congr 1 <;> apply congrArg List.flatten <;> apply List.map_congr_left <;>
    intro j hj <;> exact tailField_exact H j _ hH

def header:WF:=plus newQ (fun _=>[false])
theorem header_rep:WRep header:=plus_rep _ _ newQ_rep (ProducerBasic.const_rep _)
def body:WF:=plus oldBody tailBody
theorem body_rep:WRep body:=plus_rep _ _ oldBody_rep tailBody_rep
def serialize:WF:=fun w=>mark (header w++body w)
theorem serialize_rep:WRep serialize:=wordComp mark _
  PCMMarker.marker_rep (plus_rep _ _ header_rep body_rep)
theorem serialize_exact (H:Code) (hH:Legal .search H):
    serialize (markedCode .search H)=markedCode .search (flagged H):=by
  simp only [serialize,header,body,plus,newQ_exact _ hH,oldBody_exact _ hH,tailBody_exact _ hH]
  simp [markedCode,flagged,bodyBits,blocks,List.map_append,List.flatten_append,List.append_assoc,U]

/-- Outer actual source-status code: compose the variable flagged table
with the existing exact variable normalized table and actual native
branch linker. The final SAT gate is constant; the source is variable. -/
def originalInput (H:Code) (x:Word):Word:=encode [markedCode .search H,x]
def normalizeArg:WF:=packFields [fun w=>serialize (nth 0 w),nth 1]
theorem normalizeArg_rep:WRep normalizeArg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact wordComp _ _ serialize_rep (nth_rep _)
  · exact nth_rep _
def normalized:WF:=fun w=>ControllerNormalizeTable1067.serialize (normalizeArg w)
theorem normalized_rep:WRep normalized:=
  wordComp _ _ ControllerNormalizeTable1067.serialize_rep normalizeArg_rep
theorem normalized_exact (H:Code) (x:Word) (hH:Legal .search H):
    normalized (originalInput H x)=markedCode .decision (NormalizedSearch.code (flagged H) x):=by
  have he:normalizeArg (originalInput H x)=ControllerNormalizeAddress1067.ctx (flagged H) x:=by
    unfold normalizeArg packFields
    simp only [List.map_cons,List.map_nil]
    rw [show nth 0 (originalInput H x)=markedCode .search H from nth_encode _ _ (by simp),
      show nth 1 (originalInput H x)=x from nth_encode _ _ (by simp),serialize_exact H hH]
    rfl
  rw [normalized,he]
  exact ControllerNormalizeTable1067.serialize_exact _ _ (flagged_legal H hH)

def originalSerialize:WF:=ControllerStageNative.link normalized
  (ControllerStageNative.literal StatusSAT1317.code) (num 0) (num 0)
theorem originalSerialize_rep:WRep originalSerialize:=
  ControllerStageNative.link_rep _ _ _ _ normalized_rep (ControllerStageNative.literal_rep _) (num_rep _) (num_rep _)
theorem originalSerialize_exact (H:Code) (x:Word) (hH:Legal .search H):
    originalSerialize (originalInput H x)=markedCode .decision (StatusSAT1317.originalCode H x):=by
  unfold originalSerialize StatusSAT1317.originalCode StatusSAT1317.positiveCode
  exact ControllerStageNative.link_exact (normalized_exact H x hH) rfl rfl rfl
    (NormalizedSearch.code_legal _ _ (flagged_legal H hH)) StatusSAT1317.code_legal
    (Nat.zero_le _) (Nat.zero_le _)

#print axioms serialize_rep
#print axioms serialize_exact
#print axioms originalSerialize_rep
#print axioms originalSerialize_exact
end
end ATG.PaperII.FlaggedWRep1325
