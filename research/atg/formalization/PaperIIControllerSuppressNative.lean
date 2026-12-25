import PaperIIControllerStripCode
import PaperIIPCMSourceNormalization
set_option maxHeartbeats 600000
namespace ATG.PaperII.ControllerSuppressNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMWordCompFull
open ControllerWordOps PCMPermitTableAlgebra
open CanonicalClockNative (U)
open ConePack Loader
open ControllerStripNative (flattenFields flattenFields_rep flattenFields_exact value value_rep)
noncomputable section

def input (C:Code)(j:Nat):Word:=pairRaw (U j) (markedCode .search C)
def q:WF:=fun w=>PCMCodeShape.qWord (right w)
theorem q_rep:WRep q:=wordComp PCMCodeShape.qWord right PCMCodeShape.qWord_rep PCMRight.right_rep
def rowTable:WF:=fun w=>PCMCodeTable.rows .search (right w)
theorem rowTable_rep:WRep rowTable:=wordComp (PCMCodeTable.rows .search) right (PCMCodeTable.rows_rep .search) PCMRight.right_rep
def oldRow:WF:=fun w=>PCMIndexFull.lookup (pairRaw (left w) (rowTable w))
theorem oldRow_rep:WRep oldRow:=wordComp PCMIndexFull.lookup (fun w=>pairRaw (left w) (rowTable w))
  PCMIndexFull.lookup_rep (PCMPairFull.pair _ _ PCMLeft.left_rep rowTable_rep)
def field (i:Nat):WF:=fun w=>nth i (oldRow w)
theorem field_rep (i:Nat):WRep (field i):=wordComp (nth i) oldRow (nth_rep _) oldRow_rep
def accepted:Word→Bool:=eq (readDest q oldRow) q
theorem accepted_rep:BRep accepted:=eq_rep _ _ (readDest_rep _ _ q_rep oldRow_rep) q_rep
def newOut:WF:=sel accepted (value 0) (field 6)
theorem newOut_rep:WRep newOut:=sel_rep _ _ _ accepted_rep (value_rep _) (field_rep _)
def emitRow:WF:=flattenFields [field 0,field 1,field 2,field 3,field 4,field 5,newOut]
theorem emitRow_rep:WRep emitRow:=by
  apply flattenFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact field_rep 0
  exact field_rep 1
  exact field_rep 2
  exact field_rep 3
  exact field_rep 4
  exact field_rep 5
  exact newOut_rep

def sourceRow (C:Code)(j:Nat):Row:=C.rows.getD j ⟨0,[]⟩
theorem oldRow_exact (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*36):
    oldRow (input C j)=PCMRecordCanonical.codeRecord C.q (sourceRow C j):=by
  have hR:rowTable (input C j)=encode (C.rows.map (PCMRecordCanonical.codeRecord C.q)):=by
    unfold rowTable input
    rw [right_pair,PCMCodeTable.rows_exact _ _ _ (serialize_exact _ _ hc)]
  have hi:j<C.rows.length:=by rw [hc.2.1,search_scans];omega
  rw [oldRow,hR,show left (input C j)=U j from left_pair _ _,PCMIndexFull.lookup_encoded]
  simp [U,List.getElem?_map,List.getElem?_eq_getElem hi,sourceRow,List.getD_eq_getElem?_getD]

theorem emitRow_exact (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*36):
    emitRow (input C j)=rowBits .search C.q
      (PCMSearchTwin.row (PCMNormalizeSearch.suppress (PCMSearchDecode.decode C hc)) (j/36) (j%36/9) (j%9/3) (j%3)):=by
  let w:=input C j
  let r:=sourceRow C j
  have hi:j<C.rows.length:=by rw [hc.2.1,search_scans];omega
  have hR:rowOK .search C.q r=true:=hc.2.2 _ (getD_mem hi)
  have hl:r.actions.length=6:=(rowOK_iff _ _ _).mp hR |>.2.1
  have hd:r.dest≤C.q+1:=(rowOK_iff _ _ _).mp hR |>.1
  have hQ:q w=U C.q:=by unfold q w input;rw [right_pair,qSearch_exact _ hc]
  have hOld:oldRow w=PCMRecordCanonical.codeRecord C.q r:=oldRow_exact _ _ hc hj
  have hDest:readDest q oldRow w=U r.dest:=readDest_exact _ _ _ _ _ hQ hOld hd
  have hAc:accepted w=decide (r.dest=C.q):=by
    unfold accepted eq PCMRecordHeadStep.eqW eqPair
    rw [left_pair,right_pair,hDest,hQ]
    exact CanonicalClockNative.unary_eq _ _
  have hF:field 0 w=beBits (width C.q) r.dest:=by rw [field,hOld,PCMRecordCanonical.dest_nth]
  have hA (i:Nat)(hi:i<6):field (i+1) w=beBits 2 (r.actions.getD i 0):=by
    rw [field,hOld,PCMRecordCanonical.action_nth _ _ _ (by omega:i<r.actions.length)]
  have hRaw:PCMSearchDecode.rawRow C (j/36) (j%36/9) (j%9/3) (j%3)=r:=by
    unfold PCMSearchDecode.rawRow r sourceRow
    rw [show j/36*36+(j%36/9*9+j%9/3*3+j%3)=j by omega]
  have hO:newOut w=beBits 2 (if r.dest=C.q then 0 else r.actions.getD 5 0):=by
    unfold newOut sel
    rw [hAc,hA 5 (by decide)]
    by_cases h:r.dest=C.q <;> simp [h,value]
  change emitRow w=_
  rw [emitRow,flattenFields_exact]
  simp only [List.map_cons,List.map_nil,hF,hA 0 (by decide),hA 1 (by decide),hA 2 (by decide),
    hA 3 (by decide),hA 4 (by decide),hO]
  simp only [PCMSearchTwin.row,PCMNormalizeSearch.suppress,PCMNormalizeSearch.suppressAction,
    PCMSearchDecode.decode,PCMSearchDecode.act]
  rw [hRaw]
  by_cases h:r.dest=C.q <;> simp [h,rowBits,blocks]

def rowBound (w:Word):Word:=dec (times PCMCodeShape.qWord (num 36)) w
theorem rowBound_rep:WRep rowBound:=dec_rep _ (times_rep _ _ PCMCodeShape.qWord_rep (num_rep _))
def body (w:Word):Word:=PCMFlattenFull.flatten (tableOf emitRow rowBound id w)
theorem body_rep:WRep body:=wordComp PCMFlattenFull.flatten (tableOf emitRow rowBound id) PCMFlattenFull.flatten_rep
  (tableOf_rep PCMPermitTableFull.table _ _ _ emitRow_rep rowBound_rep PCMIdentity.identity_rep)
def header (w:Word):Word:=PCMCodeShape.qWord w++[false]
theorem header_rep:WRep header:=ProducerClockFields.append_rep PCMCodeShape.qWord (fun _=>[false])
  PCMCodeShape.qWord_rep (ProducerBasic.const_rep _)
def serialize (w:Word):Word:=mark (header w++body w)
theorem serialize_rep:WRep serialize:=wordComp mark (fun w=>header w++body w) PCMMarker.marker_rep
  (ProducerClockFields.append_rep header body header_rep body_rep)
theorem rowBound_exact (C:Code)(hc:Legal .search C):(rowBound (markedCode .search C)).length+1=C.q*36:=by
  rw [rowBound,dec,times_U,qSearch_exact _ hc]
  simp only [num,U,List.length_replicate,PCMRecordHeadStep.predWord_unary]
  have h:=hc.1
  omega
theorem body_exact (C:Code)(hc:Legal .search C):
    body (markedCode .search C)=bodyBits .search C.q
      (PCMSearchTwin.code (PCMNormalizeSearch.suppress (PCMSearchDecode.decode C hc))).rows:=by
  rw [body,tableOf_exact,rowBound_exact _ hc,PCMFlattenFull.flatten_encoded]
  unfold bodyBits blocks PCMSearchTwin.code
  simp only [PCMNormalizeSearch.suppress,PCMSearchDecode.decode,List.map_map,id_eq,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  exact emitRow_exact _ _ hc (List.mem_range.mp hj)
theorem serialize_exact (C:Code)(hc:Legal .search C):
    serialize (markedCode .search C)=markedCode .search
      (PCMSearchTwin.code (PCMNormalizeSearch.suppress (PCMSearchDecode.decode C hc))):=by
  rw [serialize,header,qSearch_exact _ hc,body_exact _ hc]
  change mark (U C.q++[false]++bodyBits .search C.q
    (PCMSearchTwin.code (PCMNormalizeSearch.suppress (PCMSearchDecode.decode C hc))).rows)=
    mark (U C.q++false::bodyBits .search C.q
    (PCMSearchTwin.code (PCMNormalizeSearch.suppress (PCMSearchDecode.decode C hc))).rows)
  simp [List.append_assoc]

#print axioms emitRow_rep
#print axioms oldRow_exact
#print axioms emitRow_exact
#print axioms serialize_rep
#print axioms rowBound_exact
#print axioms body_exact
#print axioms serialize_exact
end
end ATG.PaperII.ControllerSuppressNative
