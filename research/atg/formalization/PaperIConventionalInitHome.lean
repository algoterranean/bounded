import PaperIConventionalInitPrelude
import PaperIConventionalPreparedTrace
import PaperIConventionalBoundaries
import PaperIConventionalExpandLoop

/-! Return to the first cell of the fully materialized grid using the
actual reverse sweep in zero left-direction mode. No payload is altered. -/
namespace PaperI.ConventionalInit
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape
open PaperI.ConventionalTrack
noncomputable section
set_option maxHeartbeats 1000000

def enterBack : TM 1 where
  start:=0
  transition _ s:=⟨.halted .accept,s,.left⟩
def enterHome : TM 2 where
  start:=0
  transition q s:=if q.val=0 then ⟨.running 1,s,.right⟩ else ⟨.halted .accept,s,.right⟩

def homePre := seq enterBack (backMachine zeroCarry)
def home := seq homePre enterHome

theorem home_run (cols:List Column) (B:Column) (bs:List Column) (he:cols=B::bs) :
    ∃ t,t≤12*cols.length+6 ∧
      steps home ⟨.running home.start,fromRight ((gridSymbols cols).reverse++[.mark,.mark]) [.mark]⟩ t=
      ⟨.halted .accept,fromRight [.mark,.mark] (gridSymbols cols++[.mark])⟩ := by
  have h0:=step_left enterBack 0 .mark .mark (.halted .accept) ((gridSymbols cols).reverse++[.mark,.mark]) [] rfl
  have hb:=no_back_origin zeroCarry cols B bs he [] [.mark]
  have hterm:PNP.TM.step (backMachine zeroCarry)
    ⟨.running (fwdState (fwdNext B) 5 3),fromLeft [.mark] (.mark::(gridSymbols cols++[.mark]))⟩=
    ⟨.halted .accept,fromLeft [.mark] (.mark::(gridSymbols cols++[.mark]))⟩:=by
      simp [PNP.TM.step,fromLeft,Tape.read,Tape.write,applyMove,back_transition,backAction]
  have h1:=chain hb (j:=1) hterm
  obtain ⟨k,hk,hr⟩:=seq_bounded_runs enterBack (backMachine zeroCarry) _ _ _ 1 _ .accept h0 h1
  have h2:steps enterHome ⟨.running enterHome.start,fromLeft [.mark] (.mark::(gridSymbols cols++[.mark]))⟩ 2 =
      ⟨.halted .accept,fromRight [.mark,.mark] (gridSymbols cols++[.mark])⟩:=by
    generalize hgrid:gridSymbols cols=word
    cases word <;> rfl
  obtain ⟨t,ht,hfinal⟩:=seq_bounded_runs homePre enterHome _ _ _ k 2 .accept hr h2
  exact ⟨t,by omega,hfinal⟩

def initialColumns (F : List Bool) (b:Nat) : List Column :=
  originColumn::(rawTail F b).map sourceColumn

theorem initial_columns_length (F:List Bool) (b:Nat) :
    (initialColumns F b).length=F.length+b+1 := by simp [initialColumns,rawTail_length,Nat.add_comm,Nat.add_assoc]

theorem initial_native_work_cell (F:List Bool) (C:PaperI.Native.Code) (T i:Nat) (j:Fin 6) (hj:j≠0) :
    nativeCell F (PaperI.Native.initial .decision (some C) T) i j=0 := by
  have hj5:j.val-1<5:=by have:=j.isLt;omega
  have hcell:(PaperI.Native.initial .decision (some C) T).workCells.getD (j.val-1) []=List.replicate (T+1) 0:=by
    change (List.replicate 5 (List.replicate (T+1) 0)).getD (j.val-1) []=_
    rw [List.getD_eq_getElem?_getD,List.getElem?_replicate,if_pos hj5]
    rfl
  apply Fin.ext
  simp only [nativeCell,dif_neg hj,hcell,List.getD_eq_getElem?_getD,List.getElem?_replicate]
  split <;> rfl

theorem initial_grid_eq (F:List Bool) (C:PaperI.Native.Code) (T b:Nat) :
    initialColumns F b=nativeGrid F (PaperI.Native.initial .decision (some C) T) (F.length+b) := by
  apply List.ext_getElem
  · simp [initial_columns_length,nativeGrid]
  · intro k hk hk'
    cases k with
    | zero=>
      rw [native_grid_at F _ _ 0 (by omega)]
      funext j
      change originColumn j=nativeColumn F (PaperI.Native.initial .decision (some C) T) 0 j
      apply slot_eq
      · by_cases hj:j=0 <;> simp [originColumn,nativeColumn,nativeHead,PaperI.Native.initial,hj]
      · by_cases hj:j=0
        · subst j;simp [originColumn,nativeColumn,nativeCell,PaperI.Native.inputSymbol]
        · simpa only [originColumn,nativeColumn] using (initial_native_work_cell F C T 0 j hj).symm
    | succ k=>
      have hlen:k<F.length+b:=by simpa [initial_columns_length] using hk
      rw [native_grid_at F _ _ (k+1) (by omega)]
      simp only [initialColumns,List.getElem_cons_succ,List.getElem_map]
      change sourceColumn ((rawTail F b)[k]'(by rwa [rawTail_length]))=
        nativeColumn F (PaperI.Native.initial .decision (some C) T) (k+1)
      funext j
      apply slot_eq
      · by_cases hj:j=0 <;> simp [sourceColumn,branchColumn,nativeColumn,nativeHead,PaperI.Native.initial,hj]
      · by_cases hj:j=0
        · subst j
          apply Fin.ext
          change (sourceColumn ((rawTail F b)[k]'(by rwa [rawTail_length])) 0).value.val=
            PaperI.Native.inputSymbol F (k+1)
          by_cases hF:k<F.length
          · have ha:(rawTail F b)[k]'(by rwa [rawTail_length])=bitToSymbol F[k] := by
              simp [rawTail,List.getElem_append_left (by simpa using hF),hF]
            rw [ha]
            cases he:F[k] <;> simp [sourceColumn,branchColumn,tokenBranch,bitToSymbol,PaperI.Native.inputSymbol,
              show k+1≤F.length by omega,PaperI.Native.bitNat,List.getD_eq_getElem?_getD,hF,he]
          · have ha:(rawTail F b)[k]'(by rwa [rawTail_length])=.mark := by
              unfold rawTail
              rw [List.getElem_append_right (show (F.map bitToSymbol).length≤k by simpa using (Nat.le_of_not_gt hF)),List.getElem_replicate]
            rw [ha]
            simp [sourceColumn,branchColumn,tokenBranch,PaperI.Native.inputSymbol,show ¬k+1≤F.length by omega]
        · simp only [sourceColumn,branchColumn,nativeColumn,hj,if_false]
          exact (initial_native_work_cell F C T (k+1) j hj).symm

#print axioms home_run
#print axioms initial_columns_length
#print axioms initial_native_work_cell
#print axioms initial_grid_eq
end
end PaperI.ConventionalInit
