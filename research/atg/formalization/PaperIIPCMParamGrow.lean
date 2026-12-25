import PaperIIPCMTablesLoopFull
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMParamGrow
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter iter_add)
open SourceVirtualInput (inputTape data_at input_length)
open PCMTablesUnaryGrow (spec action tick start grow_preserve)

theorem word_positive (L : Nat) (V : Bits) (j : Nat) (hj:1≤j) (hji:j≤V.length) :
    (inputTape L V).getD j 0≠0 := by
  rw [data_at,if_neg (by omega),if_pos hji]
  cases (V.getD (j-1) false) <;> decide

theorem pass_pair (F V:Bits) (T h b L j:Nat) (A:List Nat)
    (hh:h≤F.length+1) (hj:j<V.length) (hi:V.length+1≤L)
    (S:Sector A b L 0 (fun k=>(inputTape L V).getD k 0)) :
    iter (step .decision (some (code spec)) F) (cfg T 5 h (cell b (j+1)) A) 2=
      cfg T 5 h (cell b (j+2)) A := by
  have hd:= (S.cells (j+1) (by omega))
  have hn:A.getD (cell b (j+1)) 0≠0:=hd ▸ word_positive L V (j+1) (by omega) (by omega)
  have hn':A[cell b (j+1)]?.getD 0≠0:=by simpa only [List.getD_eq_getElem?_getD] using hn
  have h0:=tick F T 5 h (cell b (j+1)) A (by decide) hh S.good
  have h1:=tick F T 6 h (cell b (j+1)+1) A (by decide) hh S.good
  simp [action,hn,hn',moveHead,PCMRight.set_same] at h0 h1
  simp only [iter]
  rw [h0,h1]
  congr 1

theorem seek (F V:Bits) (T h b L n:Nat) (A:List Nat)
    (hh:h≤F.length+1) (hn:n≤V.length) (hi:V.length+1≤L)
    (S:Sector A b L 0 (fun k=>(inputTape L V).getD k 0)) :
    iter (step .decision (some (code spec)) F) (cfg T 5 h (cell b 1) A) (2*n)=
      cfg T 5 h (cell b (n+1)) A := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [show 2*(n+1)=2*n+2 by omega,iter_add,ih (by omega)]
    exact pass_pair F V T h b L n A hh (by omega) hi S

theorem grow_run (F V:Bits) (T h b L:Nat) (A:List Nat)
    (hh:h≤F.length+1) (hi:V.length+1≤L)
    (S:Sector A b L 0 (fun k=>(inputTape L V).getD k 0)) :
    iter (step .decision (some (code spec)) F) (cfg T 0 h b A) (2*V.length+6)=
      cfg T spec.q h (cell b (V.length+1)) (A.set (cell b (V.length+1)) 2) := by
  have h0:=start F T h b 5 A hh S.good (by decide)
  have h1:=seek F V T h b L V.length A hh (by omega) hi S
  have hd:A.getD (cell b (V.length+1)) 0=0:=(S.cells (V.length+1) hi).trans (SourceGeneratorWire.input_head L V)
  have h2:=tick F T 5 h (cell b (V.length+1)) A (by decide) hh S.good
  rw [hd] at h2
  simp [action,moveHead,spec] at h2
  rw [show 2*V.length+6=(5+2*V.length)+1 by omega,iter,iter_add,h0]
  change step .decision (some (code spec)) F
    (iter (step .decision (some (code spec)) F) (cfg T 5 h (cell b 1) A) (2*V.length))=_
  rw [h1]
  exact h2

theorem grow_sector (V:Bits) (A:List Nat) (b L:Nat) (hi:V.length+1≤L)
    (S:Sector A b L 0 (fun k=>(inputTape L V).getD k 0)) :
    Sector (A.set (cell b (V.length+1)) 2) b L 0 (fun k=>(inputTape L (V++[true])).getD k 0) := by
  have he:(inputTape L V).set (V.length+1) 2=inputTape L (V++[true]):=
    SourceGeneratorWire.input_append L V true (by omega)
  refine ⟨S.head,by simpa using S.room,?_,?_,?_,?_,set_good _ _ _ S.good (by decide)⟩
  · rw [setD_ne _ _ _ _ (by unfold cell;omega),S.left]
  · rw [show stop b L=flag b (L+1) by rfl,setD_ne _ _ _ _ (distinct_cell_flag _ _ _)]
    exact S.right
  · intro j hj
    rw [setD_ne _ _ _ _ (distinct_cell_flag _ _ _),S.flags j hj]
  · intro j hj
    rw [←he]
    by_cases h:j=V.length+1
    · subst j
      rw [setD_same _ _ _ (by have:=S.room;unfold stop flag cell at *;omega),
        setD_same _ _ _ (by rw [input_length L V (by omega)];omega)]
    · rw [setD_ne _ _ _ _ (distinct_cells _ _ _ (Ne.symm h)),S.cells j hj,
        setD_ne _ _ _ _ (Ne.symm h)]

#print axioms grow_run
#print axioms grow_sector
end ATG.PaperII.PCMParamGrow
