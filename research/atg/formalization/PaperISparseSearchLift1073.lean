import PaperISparseEnumeration1072
import PaperIILoader

namespace PaperI.SparseSearchLift1073
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.FairProducer (iterate iterate_inv)
noncomputable section
set_option maxHeartbeats 1200000

def liftRow (r:Row):Row:=⟨r.dest,[r.actions.getD 0 0,r.actions.getD 1 0,0,0,0,r.actions.getD 2 1,
  r.actions.getD 3 1,r.actions.getD 4 1,1,1,1]⟩
def liftCode (C:Code):Code:=⟨C.q,(List.range (C.q*scans .decision)).map
  (fun i=>liftRow (C.rows.getD (i/27) (defaultRow C.q)))⟩

theorem liftRow_legal (q:Nat)(r:Row)(hr:rowOK .search q r=true):rowOK .decision q (liftRow r)=true := by
  obtain ⟨hd,hl,ha⟩:=(rowOK_iff _ _ _).mp hr
  apply (rowOK_iff _ _ _).mpr
  refine ⟨hd,rfl,?_⟩
  have hfield : ∀ j<6,r.actions.getD j 0<3 := by
    intro j hj
    have hj':j<r.actions.length:=by simpa [fields] using hl.symm ▸ hj
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj']
    exact ha _ (List.getElem_mem _)
  have hfield' : ∀ j<6,r.actions.getD j 1<3 := by
    intro j hj
    have hj':j<r.actions.length:=by simpa [fields] using hl.symm ▸ hj
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj']
    exact ha _ (List.getElem_mem _)
  simp only [liftRow,List.mem_cons,List.not_mem_nil,or_false]
  intro a ha'
  rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hfield 0 (by decide)
  · exact hfield 1 (by decide)
  · decide
  · decide
  · decide
  · exact hfield' 2 (by decide)
  · exact hfield' 3 (by decide)
  · exact hfield' 4 (by decide)
  · decide
  · decide
  · decide

theorem liftCode_legal (C:Code)(hc:Legal .search C):Legal .decision (liftCode C) := by
  refine ⟨hc.1,by simp [liftCode],?_⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hr
  have hi':i/27<C.rows.length:=by
    have h:=List.mem_range.mp hi
    rw [hc.2.1,search_scans]
    rw [decision_scans] at h
    omega
  have hrow:C.rows.getD (i/27) (defaultRow C.q)∈C.rows:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
    exact List.getElem_mem _
  exact liftRow_legal _ _ (hc.2.2 _ hrow)

def liftCfg (T:Nat)(c:Config):Config:=
  ⟨c.state,c.inputHead,c.workHeads++[0,0,0],c.workCells++List.replicate 3 (List.replicate (T+1) 0),[]⟩

theorem initial_exact (C:Code)(T:Nat)(hc:Legal .search C):
    initial .decision (some (liftCode C)) T=liftCfg T (initial .search (some C) T) := by
  have hq:=hc.1
  have hC:C.rows≠[]:=by
    intro h
    have hh:=hc.2.1
    rw [h] at hh
    simp [search_scans] at hh
    omega
  simp [initial,liftCfg,liftCode,tapes,hC,List.isEmpty_iff,decision_scans,show C.q≠0 by omega]

theorem scan_exact (T:Nat)(c:Config)(hh:c.workHeads.length=2)(hc:c.workCells.length=2):
    scannedWork .decision (liftCfg T c)=scannedWork .search c++[0,0,0] := by
  simp only [scannedWork,tapes,List.range_succ,List.range_zero,List.nil_append,List.map_append,List.map_cons,List.map_nil]
  simp [liftCfg,List.getD_eq_getElem?_getD,hh,hc]

theorem rule_exact (C:Code)(F:Bits)(T:Nat)(c:Config)(hc:Legal .search C)
    (hi:c.state<C.q)(hh:c.workHeads.length=2)(hw:c.workCells.length=2)
    (htr:∀ a∈scannedWork .search c,a<3):
    actualRule .decision (liftCode C) F (liftCfg T c)=liftRow (actualRule .search C F c) := by
  have hi' := rowIndex_bound .search C.q c.state (inputSymbol F c.inputHead) (scannedWork .search c)
    hi (inputSymbol_bound _ _) (by simp [scannedWork]) htr
  have hidx : rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .search c++[0,0,0])=
      27*rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c) := by
    simp [rowIndex,scanCode,List.foldl_append,search_scans,decision_scans]
    omega
  have hIdx:27*rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)<C.q*scans .decision:=by
    simp [search_scans] at hi';rw [decision_scans];omega
  unfold actualRule
  rw [scan_exact T c hh hw]
  change (liftCode C).rows.getD (rowIndex .decision c.state (inputSymbol F c.inputHead) _) _=_
  rw [hidx]
  rw [liftCode,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hIdx]
  simp

theorem apply_exact (C:Code)(F:Bits)(T:Nat)(c:Config)(r:Row)
    (hh:c.workHeads.length=2)(hw:c.workCells.length=2):
    applyRow .decision F (liftCfg T c) (liftRow r)=liftCfg T (applyRow .search F c r) := by
  simp [applyRow,tapes,liftCfg,liftRow,List.range_succ,List.getD_eq_getElem?_getD,List.getElem?_append,hh,hw,
    moveHead,appendAction]

theorem step_exact (C:Code)(F:Bits)(T i:Nat)(c:Config)(hc:Legal .search C)
    (hInv:Inv .search (some C) F T i c):
    step .decision (some (liftCode C)) F (liftCfg T c)=liftCfg T (step .search (some C) F c) := by
  by_cases h:c.state<C.q
  · have hd:(liftCfg T c).state<(liftCode C).q:=h
    simp only [step,h,hd,if_pos]
    rw [rule_exact _ _ _ _ hc h hInv.2.2.1 hInv.2.2.2.2.1 (inv_scanned hInv)]
    exact apply_exact C _ _ _ _ hInv.2.2.1 hInv.2.2.2.2.1
  · have hd:¬(liftCfg T c).state<(liftCode C).q:=h
    simp [step,h,hd]

theorem iterate_exact (C:Code)(F:Bits)(T i:Nat)(hc:Legal .search C):
    iterate (step .decision (some (liftCode C)) F) (initial .decision (some (liftCode C)) T) i=
      liftCfg T (iterate (step .search (some C) F) (initial .search (some C) T) i) := by
  induction i with
  | zero=>exact initial_exact C T hc
  | succ i ih=>
    rw [iterate,iterate,ih,step_exact _ _ _ i _ hc (iterate_inv _ _ _ _ _ (serialize_exact _ _ hc))]

#print axioms liftCode_legal
#print axioms initial_exact
#print axioms rule_exact
#print axioms apply_exact
#print axioms iterate_exact
end
end PaperI.SparseSearchLift1073
