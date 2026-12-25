import PaperIIPCMRecordWireShapeBase
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordWireShape
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot PCMRecordCodeRow PCMRecordHeadStep PCMRecordTapeStep PCMRecordCompose PCMRecordTritStream PCMRecordOutputShape ConePack
theorem rowInput_arity (q n T:Nat) (rec:Word):arity 4 (rowInput q n T rec)=true:=
  (arity_encode_exact _ _).mpr rfl

theorem rowInput_record (q n T:Nat) (rec:Word):nth 3 (rowInput q n T rec)=rec:=nth_encode _ _ (by simp)

theorem qWidth_exact (q n T:Nat) (rec:Word):(qWidth (rowInput q n T rec)).length=q+2 := by
  unfold qWidth rowInput
  rw [nth_encode _ _ (by simp)]
  simp

theorem nWidth_exact (q n T:Nat) (rec:Word):(nWidth (rowInput q n T rec)).length=n+2 := by
  unfold nWidth rowInput
  rw [nth_encode _ _ (by simp)]
  simp

theorem tWidth_exact (q n T:Nat) (rec:Word):tWidth (rowInput q n T rec)=List.replicate (T+1) true := by
  unfold tWidth rowInput
  rw [nth_encode _ _ (by simp)]
  change List.replicate T true++List.replicate 1 true=_
  rw [←List.replicate_add]

theorem cellsWidth_exact (q n T:Nat) (rec:Word):(cellsWidth (rowInput q n T rec)).length=2*(T+1) := by
  simp [cellsWidth,tWidth_exact];omega

theorem inField_exact (q n T:Nat) (rec:Word) (j:Nat):
    inField j (rowInput q n T rec)=nth j rec := by rw [inField,rowInput_record]

theorem wireFields_length (k:Kind) (w:WireRow) (hh:w.workHeads.length=tapes k) (hc:w.workCells.length=tapes k):
    (wireFields w).length=4+2*tapes k := by simp [wireFields,hh,hc];omega

theorem wire_nth (w:WireRow) (j:Nat) (hj:j<(wireFields w).length):
    nth j (wireRecord w)=(wireFields w)[j] := nth_encode _ _ hj

theorem wire_state (w:WireRow):nth 0 (wireRecord w)=w.state:=by
  rw [wire_nth _ _ (by simp [wireFields])]
  rfl

theorem wire_input (w:WireRow):nth 1 (wireRecord w)=w.inputHead:=by
  rw [wire_nth _ _ (by simp [wireFields])]
  rfl

theorem wire_head (k:Kind) (w:WireRow) (i:Nat) (hi:i<tapes k) (hh:w.workHeads.length=tapes k):
    nth (2+i) (wireRecord w)=w.workHeads.getD i [] := by
  rw [wire_nth _ _ (by simp [wireFields,hh];omega)]
  unfold wireFields
  rw [List.getElem_append_left (by simp [hh];omega),List.getElem_append_left (by simp [hh];omega),
    List.getElem_append_right (by simp)]
  simp [hh,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show i<w.workHeads.length by omega)]

theorem wire_cells (k:Kind) (w:WireRow) (i:Nat) (hi:i<tapes k)
    (hh:w.workHeads.length=tapes k) (hc:w.workCells.length=tapes k):
    nth (2+tapes k+i) (wireRecord w)=(w.workCells.getD i []).flatten := by
  rw [wire_nth _ _ (by simp [wireFields,hh,hc];omega)]
  unfold wireFields
  rw [List.getElem_append_left (by simp [hh,hc];omega),List.getElem_append_right (by simp [hh];omega)]
  simp [hh,hc,show 2+tapes k+i-(tapes k+1+1)=i by omega,List.getElem_map,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show i<w.workCells.length by omega)]

theorem wire_outLength (k:Kind) (w:WireRow) (hh:w.workHeads.length=tapes k) (hc:w.workCells.length=tapes k):
    nth (2+2*tapes k) (wireRecord w)=w.outLength := by
  rw [wire_nth _ _ (by simp [wireFields,hh,hc];omega)]
  unfold wireFields
  rw [List.getElem_append_right (by simp [hh,hc];omega)]
  simp [hh,hc,show 2+2*tapes k-(tapes k+tapes k+1+1)=0 by omega]

theorem wire_outBits (k:Kind) (w:WireRow) (hh:w.workHeads.length=tapes k) (hc:w.workCells.length=tapes k):
    nth (3+2*tapes k) (wireRecord w)=w.outBits := by
  rw [wire_nth _ _ (by simp [wireFields,hh,hc];omega)]
  unfold wireFields
  rw [List.getElem_append_right (by simp [hh,hc];omega)]
  simp [hh,hc,show 3+2*tapes k-(tapes k+tapes k+1+1)=1 by omega]

end ATG.PaperII.PCMRecordWireShape

#print axioms ATG.PaperII.PCMRecordWireShape.rowInput_arity
#print axioms ATG.PaperII.PCMRecordWireShape.rowInput_record
#print axioms ATG.PaperII.PCMRecordWireShape.qWidth_exact
#print axioms ATG.PaperII.PCMRecordWireShape.nWidth_exact
#print axioms ATG.PaperII.PCMRecordWireShape.tWidth_exact
#print axioms ATG.PaperII.PCMRecordWireShape.cellsWidth_exact
#print axioms ATG.PaperII.PCMRecordWireShape.inField_exact
#print axioms ATG.PaperII.PCMRecordWireShape.wireFields_length
#print axioms ATG.PaperII.PCMRecordWireShape.wire_nth
#print axioms ATG.PaperII.PCMRecordWireShape.wire_state
#print axioms ATG.PaperII.PCMRecordWireShape.wire_input
#print axioms ATG.PaperII.PCMRecordWireShape.wire_head
#print axioms ATG.PaperII.PCMRecordWireShape.wire_cells
#print axioms ATG.PaperII.PCMRecordWireShape.wire_outLength
#print axioms ATG.PaperII.PCMRecordWireShape.wire_outBits
