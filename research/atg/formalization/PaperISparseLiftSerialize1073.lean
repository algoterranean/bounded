import PaperISparseSearchLift1073
import PaperIIControllerWordOps
import PaperIIPCMCodeTable
import PaperIIControllerRelocateBlock

namespace PaperI.SparseLiftSerialize1073
open PaperI.Native SparseSearchLift1073
open ATG.PaperII PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PCMCodeShape PCMRecordHeadStep PCMRecordCanonical PCMPermitTableAlgebra ConePack Loader
open CanonicalClockNative (U)
open ControllerWordOps
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 5000

def selectRow : WF:=fun w=>PCMCodeRows.rowRecord .search (pairRaw (div 27 left w) (right w))
theorem selectRow_rep:WRep selectRow:=wordComp (PCMCodeRows.rowRecord .search) _
  (PCMCodeRows.rowRecord_rep .search) (PCMPairFull.pair _ _ (div_rep 27 _ PCMLeft.left_rep) PCMRight.right_rep)

def field (j:Nat):WF:=fun w=>nth j (selectRow w)
theorem field_rep (j:Nat):WRep (field j):=wordComp (nth j) selectRow (nth_rep j) selectRow_rep

def emitRow : WF:=fun w=>field 0 w++field 1 w++field 2 w++[false,false,false,false,false,false]++
  field 3 w++field 4 w++field 5 w++[false,true,false,true,false,true]
theorem emitRow_rep:WRep emitRow:=by
  unfold emitRow
  apply ProducerClockFields.append_rep
  · apply ProducerClockFields.append_rep
    · apply ProducerClockFields.append_rep
      · apply ProducerClockFields.append_rep
        · apply ProducerClockFields.append_rep
          · apply ProducerClockFields.append_rep
            · apply ProducerClockFields.append_rep
              · exact field_rep 0
              · exact field_rep 1
            · exact field_rep 2
          · exact ProducerBasic.const_rep _
        · exact field_rep 3
      · exact field_rep 4
    · exact field_rep 5
  · exact ProducerBasic.const_rep _

def block : WF:=fun w=>PCMFlattenFull.flatten (tableOf emitRow (PCMCodeParse.rowBound .decision) id w)
theorem block_rep:WRep block:=wordComp PCMFlattenFull.flatten _
  PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _ emitRow_rep (PCMCodeParse.rowBound_rep _) PCMIdentity.identity_rep)

def serialize : WF:=fun w=>mark (qWord w++[false]++block w)
theorem serialize_rep:WRep serialize:=wordComp mark _ PCMMarker.marker_rep
  (ProducerClockFields.append_rep _ _ (ProducerClockFields.append_rep _ _ qWord_rep (ProducerBasic.const_rep _)) block_rep)

theorem select_exact (C:Code)(hc:Legal .search C)(i:Nat)(hi:i<C.q*scans .decision):
    selectRow (pairRaw (U i) (markedCode .search C))=codeRecord C.q (C.rows.getD (i/27) (defaultRow C.q)) := by
  have hi':i/27<C.q*scans .search:=by rw [decision_scans] at hi;rw [search_scans];omega
  rw [selectRow,div,left_pair,right_pair,ControllerUnaryDivision.divConst_exact _ _ (by decide)]
  simp only [U,List.length_replicate]
  obtain ⟨D,hE,hq,hD,hrows,hall⟩:=parseMarked_exact (serialize_exact .search C hc)
  have hcap:C.q≤D.length:=by
    rw [hD];exact (Nat.le_mul_of_pos_right _ (by decide :0<scans .search)).trans
      (Nat.le_mul_of_pos_right _ (by unfold rowWidth width;omega))
  have he:markedCode .search C=mark (U C.q++[false]++D):=by simpa [U,List.append_assoc] using hE
  rw [he]
  change PCMCodeRows.rowRecord .search (PCMCodeRows.input C.q D (i/27))=_
  rw [PCMCodeTable.code_row_literal _ _ _ _ hcap hD hi']
  rw [hrows]
  simp [bodyRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi']

theorem emit_exact (C:Code)(hc:Legal .search C)(i:Nat)(hi:i<C.q*scans .decision):
    emitRow (pairRaw (U i) (markedCode .search C))=rowBits .decision C.q
      (liftRow (C.rows.getD (i/27) (defaultRow C.q))) := by
  let r:=C.rows.getD (i/27) (defaultRow C.q)
  have hi':i/27<C.rows.length:=by rw [hc.2.1,search_scans];rw [decision_scans] at hi;omega
  have hr:r∈C.rows:=by
    unfold r;rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'];exact List.getElem_mem _
  have hl:r.actions.length=6:=(rowOK_iff _ _ _).mp (hc.2.2 _ hr) |>.2.1
  have h0:field 0 (pairRaw (U i) (markedCode .search C))=beBits (width C.q) r.dest:=by
    rw [field,select_exact _ hc i hi];exact dest_nth _ _
  have hf (j:Nat)(hj:j<5):field (j+1) (pairRaw (U i) (markedCode .search C))=
      beBits 2 (r.actions.getD j 0):=by
    rw [field,select_exact _ hc i hi];exact action_nth _ r _ (by omega)
  have hget (j:Nat)(hj:j<5):r.actions.getD j 1=r.actions.getD j 0:=by
    have h:j<r.actions.length:=by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  unfold emitRow
  rw [h0,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 4 (by decide)]
  change _=rowBits .decision C.q (liftRow r)
  simp [rowBits,liftRow,blocks,beBits]
  have h2:=hget 2 (by decide);have h3:=hget 3 (by decide);have h4:=hget 4 (by decide)
  simp only [List.getD_eq_getElem?_getD] at h2 h3 h4
  rw [h2,h3,h4]
  simp

theorem serialize_exact_lift (C:Code)(hc:Legal .search C):
    serialize (markedCode .search C)=markedCode .decision (liftCode C) := by
  have hq:=ControllerWordOps.qSearch_exact C hc
  have hdim: (PCMCodeParse.rowBound .decision (markedCode .search C)).length+1=C.q*scans .decision:=by
    have hh:=(dimensions .decision (markedCode .search C)).2.2.1
    rw [hq] at hh
    simp only [U,List.length_replicate] at hh
    rw [PCMCodeParse.rowBound,predWord_tail,List.length_tail,hh]
    have h:=hc.1;rw [decision_scans];omega
  unfold serialize block
  rw [hq,tableOf_exact,hdim,PCMFlattenFull.flatten_encoded]
  have hbody:(List.range (C.q*scans .decision)).map
      (fun i=>emitRow (pairRaw (U i) (markedCode .search C)))=
        (List.range (C.q*scans .decision)).map (fun i=>rowBits .decision C.q
          (liftRow (C.rows.getD (i/27) (defaultRow C.q)))):=by
    apply List.map_congr_left
    intro i hi
    exact emit_exact _ hc i (List.mem_range.mp hi)
  simp only [id_eq,U] at hbody ⊢
  rw [hbody]
  simp [markedCode,liftCode,bodyBits,blocks,List.map_map,Function.comp_def,List.append_assoc,mark]

#print axioms serialize_rep
#print axioms emit_exact
#print axioms serialize_exact_lift
end
end PaperI.SparseLiftSerialize1073
