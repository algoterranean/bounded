import PaperIConventionalInitializer
namespace A2942
open PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.Complexity PNP.Strings
open PaperI.ConventionalTrack PaperI.ConventionalInit
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def blankColumn : Column := sourceColumn .mark

def finishMark : TM 1 where
  start:=0
  transition _ _ := ⟨.halted .accept,.mark,.stay⟩

def extendAtEnd := PNP.TM.seq (replaceCell blankColumn) finishMark

def extendGrid := PNP.TM.seq readMachine (PNP.TM.seq extendAtEnd home)

theorem gridSymbols_append (xs ys:List Column) :
    gridSymbols (xs++ys)=gridSymbols xs++gridSymbols ys := by
  simp [gridSymbols,List.map_append,List.flatten_append]

theorem reader_end (cols:List Column) :
    TapeRun readMachine
      (fromRight [.mark,.mark] (gridSymbols cols++[.mark]))
      (fromRight ((gridSymbols cols).reverse++[.mark,.mark]) [.mark])
      (12*cols.length+2) := by
  let m : Mem := readGrid (fun _=>0) cols
  have h0 := read_grid cols (fun _=>0) [.mark,.mark] [.mark]
  have h1 := read_boundary m ((gridSymbols cols).reverse++[.mark,.mark]) []
  have h2 : PNP.TM.step readMachine
      ⟨.running (readState m 0 3),fromRight ((gridSymbols cols).reverse++[.mark,.mark]) [.mark]⟩ =
      ⟨.halted .accept,fromRight ((gridSymbols cols).reverse++[.mark,.mark]) [.mark]⟩ := by
    simp [PNP.TM.step,read_transition,readAction,fromRight,Tape.read,Tape.write,applyMove]
  refine ⟨_,Nat.le_refl _,_,?_,TapeEquiv.refl _⟩
  have hh := chain (chain h0 (j:=1) h1) (j:=1) h2
  simpa [m,readMachine,Nat.add_assoc] using hh

theorem extend_end_run (left : List Symbol) :
    TapeRun extendAtEnd
      (fromRight left [.mark])
      (fromRight ((columnSymbols blankColumn).reverse++left) [.mark])
      (replaceTime 0+1) := by
  obtain ⟨k,hk,actual,hr,he⟩:=replace_run (columnSymbols blankColumn) (column_length _) .mark [] left (by simp [nonblank])
  have hinput : TapeEquiv (fromRight left [.mark]) (fromRight left [.mark,.blank]) := by
    refine ⟨rfl,ListEquiv.refl _,?_⟩
    exact (ListEquiv.append_blank []).symm
  obtain ⟨mid,hm,hme⟩:=run_of_tapeEquiv (replaceCell blankColumn) hinput hr
  have he' : TapeEquiv mid (fromRight ((columnSymbols blankColumn).reverse++left) [.blank]) := hme.trans he
  have hw : steps finishMark ⟨.running finishMark.start,
      fromRight ((columnSymbols blankColumn).reverse++left) [.blank]⟩ 1 =
      ⟨.halted .accept,fromRight ((columnSymbols blankColumn).reverse++left) [.mark]⟩ := rfl
  obtain ⟨last,hlast,hphys⟩:=run_of_tapeEquiv finishMark he' hw
  obtain ⟨t,ht,hfinal⟩:=seq_bounded_runs (replaceCell blankColumn) finishMark _ _ _ k 1 .accept hm hlast
  change k≤replaceTime 0 at hk
  exact ⟨t,by omega,last,hfinal,hphys⟩

/-- An actual ordinary single-tape TM which appends one true blank native
column to the current grid, returns to origin and retains every old cell. -/
theorem extend_grid_run (cols : List Column) (h:cols≠[]) :
    TapeRun extendGrid
      (fromRight [.mark,.mark] (gridSymbols cols++[.mark]))
      (fromRight [.mark,.mark] (gridSymbols (cols++[blankColumn])++[.mark]))
      (24*cols.length+replaceTime 0+21) := by
  have h0:=reader_end cols
  have h1:=extend_end_run ((gridSymbols cols).reverse++[.mark,.mark])
  have h1' : TapeRun extendAtEnd
      (fromRight ((gridSymbols cols).reverse++[.mark,.mark]) [.mark])
      (fromRight ((gridSymbols (cols++[blankColumn])).reverse++[.mark,.mark]) [.mark])
      (replaceTime 0+1) := by
    simpa [gridSymbols_append,gridSymbols,List.reverse_append,List.append_assoc] using h1
  have h2 : TapeRun home
      (fromRight ((gridSymbols (cols++[blankColumn])).reverse++[.mark,.mark]) [.mark])
      (fromRight [.mark,.mark] (gridSymbols (cols++[blankColumn])++[.mark]))
      (12*(cols.length+1)+6) := by
    cases cols with
    | nil => contradiction
    | cons a as =>
      obtain ⟨k,hk,hr⟩ := home_run ((a::as)++[blankColumn]) a (as++[blankColumn]) rfl
      exact ⟨k,by simpa using hk,_,hr,TapeEquiv.refl _⟩
  obtain ⟨t,ht,actual,ha,he⟩ := h0.seq (h1'.seq h2)
  exact ⟨t,by omega,actual,ha,he⟩

/-- When the represented native tape has its own current horizon, the
next unused grid column is precisely the fixed ordinary blank column. -/
theorem native_blank (F:PaperI.Native.Bits) (C:Code) (i H:Nat) (c:PaperI.Native.Config)
    (h:Inv .decision (some C) F i i c) (hi:i≤H) (hf:F.length+1≤H) :
    nativeColumn F c (H+1)=blankColumn := by
  funext j
  have hh:=head_bound F C i i H c h hi hf j
  have hne : H+1≠nativeHead c j := by omega
  apply slot_eq
  · simp [nativeColumn,blankColumn,sourceColumn,branchColumn,hne]
  · by_cases hj:j=0
    · subst j
      apply Fin.ext
      simp [nativeColumn,nativeCell,inputSymbol,blankColumn,sourceColumn,branchColumn,tokenBranch,
        show ¬ H+1≤F.length by omega]
    · have hjc : j.val-1 < c.workCells.length := by
        have hl:=h.2.2.2.2.1
        change c.workCells.length=5 at hl
        have :=j.isLt
        omega
      have hl := (h.2.2.2.2.2.1 _ (getD_mem (d:=[]) hjc)).1
      have hd : (c.workCells.getD (j.val-1) []).getD (H+1) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (c.workCells.getD (j.val-1) []).length≤H+1)]
        rfl
      apply Fin.ext
      change (nativeCell F c (H+1) j).val=(sourceColumn .mark j).value.val
      rw [cell_work_bound F C i i c h j hj,hd]
      simp [sourceColumn,branchColumn,hj]

theorem native_grid_grow (F:PaperI.Native.Bits) (C:Code) (i H:Nat) (c:PaperI.Native.Config)
    (h:Inv .decision (some C) F i i c) (hi:i≤H) (hf:F.length+1≤H) :
    nativeGrid F c (H+1)=nativeGrid F c H++[blankColumn] := by
  unfold nativeGrid
  rw [List.range_succ,List.map_append,List.map_singleton,native_blank F C i H c h hi hf]

theorem prepared_expand (F:PaperI.Native.Bits) (C:Code) (i H:Nat) (c:PaperI.Native.Config)
    (h:Inv .decision (some C) F i i c) (hi:i≤H) (hf:F.length+1≤H) :
    TapeRun extendGrid (preparedTape F c H [] []) (preparedTape F c (H+1) [] [])
      (24*(H+1)+replaceTime 0+21) := by
  have hnon : nativeGrid F c H≠[] := by
    have hl:=native_grid_length F c H
    intro he
    rw [he] at hl
    simp at hl
  have hr := extend_grid_run (nativeGrid F c H) hnon
  rw [native_grid_length F c H,←native_grid_grow F C i H c h hi hf] at hr
  exact hr

/-- The actual initializer needs only ONE budget mark to make the initial
grid, regardless of forthcoming elapsed time or degree. -/
theorem constant_initialization :
    ∃ n,∃ M:TM n,∃ p:Polynomial,∀ (F:BitString) (C:Code),
      TapeRun (PNP.TM.seq M initializer) (initTape F)
        (preparedTape F (PaperI.Native.initial .decision (some C) 0) (F.length+1) [] [])
        (p.eval F.length+initializerTime F.length 1) := by
  obtain ⟨n,M,p,hM⟩:=measureMachine_polyBounded ([1]:Polynomial)
  refine ⟨n,M,p,?_⟩
  intro F C
  obtain ⟨tf,⟨a,ha,hr,_⟩,hte⟩:=hM F
  have hx : PNP.Complexity.Polynomial.eval ([1]:Polynomial) F.length=1 := rfl
  rw [hx] at hte
  have h0 : TapeRun M (initTape F) (budgetTapeFor 1 F) (p.eval F.length) :=
    ⟨a,ha,tf,hr,hte⟩
  have h1 := initializer_run F C 0 0
  exact h0.seq h1

#print axioms constant_initialization
#print axioms native_blank
#print axioms native_grid_grow
#print axioms prepared_expand
#print axioms reader_end
#print axioms extend_end_run
#print axioms extend_grid_run
end
end A2942
