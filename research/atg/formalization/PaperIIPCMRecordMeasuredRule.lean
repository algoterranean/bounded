import PaperIIPCMRecordSelection
import PaperIIPCMRecordSensors
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordMeasuredRule
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordTransition
open PCMRecordSelection PCMRecordSensors PCMRecordCanonical PCMRecordTapeCells ConePack

/-- Only physical before-state and fixed input/table fields are supplied.
The input/work symbol ordinals are computed by genuine native sensors. -/
def measurementField (q T:Nat) (F:Word) (c:Config) (table:List Word) (j:Nat):Word :=
  match j with
  | 0=>F
  | 1=>oneHot (q+2) c.state
  | 2=>oneHot (F.length+2) c.inputHead
  | 3=>encode table
  | j+4=>if j%2=0 then oneHot (T+1) (c.workHeads.getD (j/2) 0)
    else flatTrit (c.workCells.getD (j/2) [])

def measurementRecord (k:Kind) (q T:Nat) (F:Word) (c:Config) (table:List Word):Word:=
  encode (List.ofFn (fun j:Fin (4+2*tapes k)=>measurementField q T F c table j.val))

theorem measurement_nth (k:Kind) (q T:Nat) (F:Word) (c:Config) (table:List Word) (j:Nat)
    (hj:j<4+2*tapes k):
    nth j (measurementRecord k q T F c table)=measurementField q T F c table j := by
  unfold measurementRecord
  rw [nth_encode _ _ (by simpa using hj),List.getElem_ofFn]

theorem measurement_head (q T:Nat) (F:Word) (c:Config) (table:List Word) (j:Nat):
    measurementField q T F c table (4+2*j)=oneHot (T+1) (c.workHeads.getD j 0) := by
  rw [show 4+2*j=2*j+4 by omega];simp [measurementField]

theorem measurement_cells (q T:Nat) (F:Word) (c:Config) (table:List Word) (j:Nat):
    measurementField q T F c table (5+2*j)=flatTrit (c.workCells.getD j []) := by
  rw [show 5+2*j=(2*j+1)+4 by omega];simp [measurementField,show (2*j+1)/2=j by omega]

def sensedInput (w:Word):Word:=inputUnary (pairRaw (nth 0 w) (nth 2 w))

theorem sensedInput_rep : WRep sensedInput :=
  PCMWordCompFull.wordComp inputUnary _ inputUnary_rep (PCMPairFull.pair _ _ (nth_rep 0) (nth_rep 2))

def sensedWork (j:Nat) (w:Word):Word:=workUnary (pairRaw (nth (4+2*j) w) (nth (5+2*j) w))

theorem sensedWork_rep (j:Nat):WRep (sensedWork j) :=
  PCMWordCompFull.wordComp workUnary _ workUnary_rep (PCMPairFull.pair _ _ (nth_rep _) (nth_rep _))

def measuredAddress (k:Kind): Word→Word:=
  packFields ([nth 1,sensedInput]++(List.range (tapes k)).map sensedWork++[nth 3])

theorem measuredAddress_rep (k:Kind):WRep (measuredAddress k) := by
  apply packFields_rep
  intro f hm
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hm
  rcases hm with ((he|he)|⟨j,_,he⟩)|he
  · subst f;exact nth_rep _
  · subst f;exact sensedInput_rep
  · subst f;exact sensedWork_rep _
  · subst f;exact nth_rep _

def measuredRule (k:Kind) (w:Word):Word:=ruleLookup k (measuredAddress k w)

theorem measuredRule_rep (k:Kind):WRep (measuredRule k) :=
  PCMWordCompFull.wordComp (ruleLookup k) (measuredAddress k) (ruleLookup_rep k) (measuredAddress_rep k)

theorem measured_input (k:Kind) (q T:Nat) (F:Word) (c:Config) (table:List Word)
    (hc:LocalShape k q F.length T c):
    sensedInput (measurementRecord k q T F c table)=List.replicate (inputSymbol F c.inputHead) true := by
  unfold sensedInput
  rw [measurement_nth _ _ _ _ _ _ _ (by omega),measurement_nth _ _ _ _ _ _ _ (by omega)]
  exact inputUnary_exact F c.inputHead hc.input

theorem scanned_bound (k:Kind) (q n T:Nat) (c:Config) (hc:LocalShape k q n T c) (j:Nat)
    (hj:j<tapes k):
    (c.workCells.getD j []).getD (c.workHeads.getD j 0) 0<3 := by
  have hh:c.workHeads.getD j 0<(c.workCells.getD j []).length:=by rw [hc.cells _ hj];exact hc.head _ hj
  have hm:(c.workCells.getD j []).getD (c.workHeads.getD j 0) 0∈c.workCells.getD j []:=by
    rw [getD_eq_getElem' _ _ _ hh];exact List.getElem_mem _
  exact hc.trit j hj _ hm

theorem measured_work (k:Kind) (q T:Nat) (F:Word) (c:Config) (table:List Word)
    (hc:LocalShape k q F.length T c) (j:Nat) (hj:j<tapes k):
    sensedWork j (measurementRecord k q T F c table)=
      List.replicate ((c.workCells.getD j []).getD (c.workHeads.getD j 0) 0) true := by
  unfold sensedWork
  rw [measurement_nth _ _ _ _ _ _ _ (by omega),measurement_nth _ _ _ _ _ _ _ (by omega),
    measurement_head,measurement_cells,←hc.cells _ hj]
  exact workUnary_exact _ _ (by rw [hc.cells _ hj];exact hc.head _ hj) (scanned_bound _ _ _ _ _ hc _ hj)

theorem measured_addr_exact (k:Kind) (q T:Nat) (F:Word) (c:Config) (table:List Word)
    (hc:LocalShape k q F.length T c):
    measuredAddress k (measurementRecord k q T F c table)=
      addrRecord q c.state (inputSymbol F c.inputHead) (scannedWork k c) table := by
  unfold measuredAddress packFields addrRecord
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map]
  rw [measurement_nth _ _ _ _ _ _ _ (by omega),measurement_nth _ _ _ _ _ _ _ (by omega),
    measured_input _ _ _ _ _ _ hc]
  have hw: ((List.range (tapes k)).map ((fun f:Word→Word=>f (measurementRecord k q T F c table))∘sensedWork))=
      (scannedWork k c).map (fun a=>List.replicate a true) := by
    unfold scannedWork
    rw [List.map_map]
    apply List.map_congr_left
    intro j hm
    exact measured_work _ _ _ _ _ _ hc _ (List.mem_range.mp hm)
  rw [hw]
  rfl

theorem scannedWork_good (k:Kind) (q n T:Nat) (c:Config) (hc:LocalShape k q n T c):
    ∀ a∈scannedWork k c,a<3 := by
  intro a ha
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ha
  exact scanned_bound _ _ _ _ _ hc _ (List.mem_range.mp hj)

/-- Measured actual legal lookup is the selected original native code
row, with no supplied symbol, index, or selected-row claims trusted. -/
theorem measured_actualRule (k:Kind) (T:Nat) (E F:Word) (C:Code) (c:Config)
    (hp:parseMarked k E=some C) (hc:LocalShape k C.q F.length T c) (hs:c.state<C.q):
    measuredRule k (measurementRecord k C.q T F c (C.rows.map (codeRecord C.q)))=
      codeRecord C.q (actualRule k C F c) := by
  rw [measuredRule,measured_addr_exact _ _ _ _ _ _ hc,
    ruleLookup_exact _ _ _ _ _ _ (by omega) (by simp [scannedWork])]
  have hb:=rowIndex_bound k C.q c.state (inputSymbol F c.inputHead) (scannedWork k c)
    hs (inputSymbol_bound _ _) (by simp [scannedWork]) (scannedWork_good _ _ _ _ _ hc)
  have hl:rowIndex k c.state (inputSymbol F c.inputHead) (scannedWork k c)<C.rows.length:=by
    rw [(parseMarked_rows hp).1];exact hb
  simp [actualRule,List.getElem?_map,List.getElem?_eq_getElem hl,List.getD_eq_getElem?_getD]

end ATG.PaperII.PCMRecordMeasuredRule

#print axioms ATG.PaperII.PCMRecordMeasuredRule.measurement_nth
#print axioms ATG.PaperII.PCMRecordMeasuredRule.measurement_head
#print axioms ATG.PaperII.PCMRecordMeasuredRule.measurement_cells
#print axioms ATG.PaperII.PCMRecordMeasuredRule.sensedInput_rep
#print axioms ATG.PaperII.PCMRecordMeasuredRule.sensedWork_rep
#print axioms ATG.PaperII.PCMRecordMeasuredRule.measuredAddress_rep
#print axioms ATG.PaperII.PCMRecordMeasuredRule.measuredRule_rep
#print axioms ATG.PaperII.PCMRecordMeasuredRule.measured_input
#print axioms ATG.PaperII.PCMRecordMeasuredRule.scanned_bound
#print axioms ATG.PaperII.PCMRecordMeasuredRule.measured_work
#print axioms ATG.PaperII.PCMRecordMeasuredRule.measured_addr_exact
#print axioms ATG.PaperII.PCMRecordMeasuredRule.scannedWork_good
#print axioms ATG.PaperII.PCMRecordMeasuredRule.measured_actualRule
