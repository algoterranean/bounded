import PaperIConventionalTrackRead

/-! Physical track-read bridge for the actual five-work-tape native
decision machine, with actual input sentinels and all five scanned trits.
The scan runs on a supplied sufficiently wide grid (not fresh input tape).
No source row is invented, no abstract machine step assumed. -/
namespace PaperI.ConventionalTrack
open PNP.TM PNP.TM.SegmentScan PaperI.Native
noncomputable section
set_option maxHeartbeats 800000

def nativeHead (c : PaperI.Native.Config) (j : Fin 6) : Nat :=
  if j=0 then c.inputHead else c.workHeads.getD (j.val-1) 0

def nativeCell (F : Bits) (c : PaperI.Native.Config) (i : Nat) (j : Fin 6) : Fin 4 :=
  if h:j=0 then ⟨inputSymbol F i,inputSymbol_bound _ _⟩
  else ⟨((c.workCells.getD (j.val-1) []).getD i 0)%4,Nat.mod_lt _ (by decide)⟩

def nativeColumn (F : Bits) (c : PaperI.Native.Config) (i : Nat) : Column :=
  fun j=>⟨decide (i=nativeHead c j),nativeCell F c i j⟩

def nativeGrid (F : Bits) (c : PaperI.Native.Config) (H : Nat) : List Column :=
  (List.range (H+1)).map (nativeColumn F c)

def expectedMem (F : Bits) (c : PaperI.Native.Config) : Mem :=
  fun j=>nativeCell F c (nativeHead c j) j

theorem head_bound (F : Bits) (C : Code) (T i H : Nat) (c : PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) (hi:i≤H) (hf:F.length+1≤H) (j:Fin 6) :
    nativeHead c j≤H := by
  unfold nativeHead
  split
  · exact h.2.1.trans hf
  · have hj:j.val-1<c.workHeads.length := by
      have hlen:=h.2.2.1
      change c.workHeads.length=5 at hlen
      have :=j.isLt
      omega
    exact (h.2.2.2.1 _ (getD_mem hj)).trans hi

theorem cell_work_bound (F : Bits) (C : Code) (T i : Nat) (c : PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) (j:Fin 6) (hj:j≠0) (p:Nat) :
    (nativeCell F c p j).val=(c.workCells.getD (j.val-1) []).getD p 0 := by
  have hj':j.val-1<c.workCells.length := by
    have hlen:=h.2.2.2.2.1
    change c.workCells.length=5 at hlen
    have :=j.isLt
    omega
  have hcells:=h.2.2.2.2.2.1 _ (getD_mem (d:=[]) hj')
  have hv:((c.workCells.getD (j.val-1) []).getD p 0)<3 := by
    by_cases hp:p<(c.workCells.getD (j.val-1) []).length
    · exact hcells.2 _ (getD_mem hp)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hp)]
      decide
  simp only [nativeCell,dif_neg hj]
  exact Nat.mod_eq_of_lt (by omega)

theorem column_read_eq (F : Bits) (c : PaperI.Native.Config) (m : Mem) (i : Nat) (j : Fin 6) :
    readColumn m (nativeColumn F c i) j=
      if i=nativeHead c j then nativeCell F c i j else m j := by
  simp [readColumn,nativeColumn]

theorem fold_cols (F : Bits) (c : PaperI.Native.Config) (j : Fin 6) (xs : List Nat) (m : Mem) :
    readGrid m (xs.map (nativeColumn F c)) j=
      if nativeHead c j∈xs then expectedMem F c j else m j := by
  induction xs generalizing m with
  | nil=>simp [readGrid]
  | cons x xs ih=>
    change readGrid (readColumn m (nativeColumn F c x)) _ j=_
    rw [ih,column_read_eq]
    by_cases hx:nativeHead c j∈xs
    · simp [hx]
    · by_cases he:x=nativeHead c j
      · simp [hx,he,expectedMem]
      · simp [hx,he,Ne.symm he]

theorem actual_grid_memory (F : Bits) (C : Code) (T i H : Nat) (c : PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) (hi:i≤H) (hf:F.length+1≤H) (m:Mem) :
    readGrid m (nativeGrid F c H)=expectedMem F c := by
  funext j
  unfold nativeGrid
  rw [fold_cols]
  have hh:=head_bound F C T i H c h hi hf j
  simp [List.mem_range,show nativeHead c j<H+1 by omega]

theorem expected_input (F : Bits) (c : PaperI.Native.Config) :
    (expectedMem F c 0).val=inputSymbol F c.inputHead := by
  simp [expectedMem,nativeCell,nativeHead]

def memoryWork (m : Mem) : List Nat := [(m 1).val,(m 2).val,(m 3).val,(m 4).val,(m 5).val]

theorem expected_work (F : Bits) (C : Code) (T i : Nat) (c : PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) : memoryWork (expectedMem F c)=scannedWork .decision c := by
  unfold memoryWork scannedWork
  change _=(List.range 5).map (fun j=>(c.workCells.getD j []).getD (c.workHeads.getD j 0) 0)
  rw [show List.range 5=[0,1,2,3,4] by decide]
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  constructor
  · simpa [expectedMem,nativeHead] using cell_work_bound F C T i c h 1 (by decide) (c.workHeads.getD 0 0)
  constructor
  · simpa [expectedMem,nativeHead] using cell_work_bound F C T i c h 2 (by decide) (c.workHeads.getD 1 0)
  constructor
  · simpa [expectedMem,nativeHead] using cell_work_bound F C T i c h 3 (by decide) (c.workHeads.getD 2 0)
  constructor
  · simpa [expectedMem,nativeHead] using cell_work_bound F C T i c h 4 (by decide) (c.workHeads.getD 3 0)
  · simpa [expectedMem,nativeHead] using cell_work_bound F C T i c h 5 (by decide) (c.workHeads.getD 4 0)

def rowFromMemory (C : Code) (state : Nat) (m : Mem) : Row :=
  C.rows.getD (rowIndex .decision state (m 0).val (memoryWork m)) (defaultRow C.q)

theorem actual_row_memory (C : Code) (F : Bits) (T i : Nat) (c : PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) :
    rowFromMemory C c.state (expectedMem F c)=actualRule .decision C F c := by
  simp [rowFromMemory,actualRule,expected_input,expected_work F C T i c h]

theorem actual_native_read_scan (C : Code) (F : Bits) (T i H : Nat) (c : PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) (hi:i≤H) (hf:F.length+1≤H) (m:Mem)
    (left rest : List Symbol) :
    let body:=gridSymbols (nativeGrid F c H)
    steps readMachine ⟨.running (readState m 0 0),fromRight left (body++(.mark::rest))⟩ (12*(H+1)+1) =
      ⟨.running (readState (expectedMem F c) 0 3),fromRight (body.reverse++left) (.mark::rest)⟩ := by
  have hscan:=read_grid (nativeGrid F c H) m left (.mark::rest)
  have hlen:(nativeGrid F c H).length=H+1:=by simp [nativeGrid]
  rw [hlen,actual_grid_memory F C T i H c h hi hf m] at hscan
  dsimp only
  rw [steps_add,hscan]
  exact read_boundary _ _ _

#print axioms head_bound
#print axioms cell_work_bound
#print axioms column_read_eq
#print axioms fold_cols
#print axioms actual_grid_memory
#print axioms expected_input
#print axioms expected_work
#print axioms actual_row_memory
#print axioms actual_native_read_scan
end
end PaperI.ConventionalTrack
