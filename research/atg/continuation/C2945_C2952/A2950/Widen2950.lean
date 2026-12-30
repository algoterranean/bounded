import PhysicalGrow2942
import Dynamic2934
namespace A2950
open PNP.TM PNP.TM.Tape PNP.TM.SegmentScan
open PaperI.ConventionalTrack PaperI.Native A2934
open ATG.PaperII.FairProducer (iterate iterate_inv pad_iterate)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem zero_append_read (xs:List Nat) (i:Nat) :
    (xs++[0]).getD i 0=xs.getD i 0 := by
  by_cases h:i<xs.length
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · have hh:xs.length ≤ i:=by omega
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right hh,List.getElem?_eq_none hh]
    cases i-xs.length <;> simp

theorem widen_native_grid (F:PaperI.Native.Bits) (C:Code) (T i H:Nat)
    (c:PaperI.Native.Config) (h:Inv .decision (some C) F T i c) :
    nativeGrid F (widenConfig c) H=nativeGrid F c H := by
  unfold nativeGrid
  apply List.map_congr_left
  intro p hp
  funext j
  apply slot_eq
  · rfl
  · by_cases hj:j=0
    · subst j; rfl
    · have hc:j.val-1<c.workCells.length:=by
        have hl:=h.2.2.2.2.1
        change c.workCells.length=5 at hl
        have :=j.isLt
        omega
      apply Fin.ext
      simp only [nativeColumn,nativeCell,dif_neg hj]
      rw [widen_cell hc,zero_append_read]

theorem grow_widen_inv (F:PaperI.Native.Bits) (C:Code)
    (hp:parseMarked .decision (ATG.PaperII.Loader.markedCode .decision C)=some C) (i:Nat) :
    Inv .decision (some C) F (i+1) i (widenConfig (growRun .decision C F i)) := by
  rw [grow_own .decision C F hp,widen_eq_pad,←pad_iterate .decision C F i 1 i hp le_rfl]
  exact iterate_inv .decision C F (i+1) i hp

#print axioms zero_append_read
#print axioms widen_native_grid
#print axioms grow_widen_inv
end
end A2950
