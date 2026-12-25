import PaperIConventionalBackward
import PaperIConventionalNativeRead

/-! Exact sweep-boundary physical transitions and readback of origin flags.
Two adjacent left marks are outside the grid; the right boundary is a
single mark at a flag position. A zero-direction backward sweep preserves
the grid and recovers all six flags in its first column. -/
namespace PaperI.ConventionalTrack
open PNP.TM PNP.TM.SegmentScan 
noncomputable section
set_option maxHeartbeats 900000

theorem fwd_boundary (A:ForwardPlan) (c:Carry) (left rest:List Symbol) :
    step (fwdMachine A) ⟨.running (fwdState c 0 0),fromRight left (.mark::rest)⟩ =
      ⟨.running (fwdState c 0 3),fromRight left (.mark::rest)⟩ := by
  simp [step,fromRight,Tape.read,Tape.write,applyMove,fwd_transition,fwdAction]

theorem back_boundary (L:Carry) (c:Carry) (left right:List Symbol) :
    steps (backMachine L) ⟨.running (fwdState c 5 0),fromLeft (.mark::.mark::left) right⟩ 2 =
      ⟨.running (fwdState c 5 3),fromLeft (.mark::left) (.mark::right)⟩ := by
  have h0:=step_fromLeft (backMachine L) (fwdState c 5 0) .mark .mark
    (.running (fwdState c 5 1)) (.mark::left) right (by simp [back_transition,backAction])
  change step _ (step _ ⟨.running (fwdState c 5 0),fromLeft (.mark::.mark::left) right⟩)=_
  rw [h0]
  simp [step,fromLeft,Tape.read,Tape.write,applyMove,back_transition,backAction]

theorem no_back_column (c:Carry) (B:Column) :
    backColumn (fun _=>false) c B=B := by
  funext j
  cases h:B j with
  | mk b v=>simp [backColumn,backSlot,backFlag,h]

theorem no_back_grid (c:Carry) (cols:List Column) :
    backwardGrid (fun _=>false) c cols=cols := by
  induction cols generalizing c with
  | nil=>rfl
  | cons B bs ih=>simp [backwardGrid,no_back_column,ih]

theorem finalCarry_append (c:Carry) (xs ys:List Column) :
    finalCarry c (xs++ys)=finalCarry (finalCarry c xs) ys := by
  induction xs generalizing c with
  | nil=>rfl
  | cons B bs ih=>simp [finalCarry,ih]

theorem finalCarry_reverse_cons (c:Carry) (B:Column) (bs:List Column) :
    finalCarry c (B::bs).reverse=fwdNext B := by
  simp [List.reverse_cons,finalCarry_append,finalCarry]

theorem no_back_origin (c:Carry) (cols:List Column) (B:Column) (bs:List Column)
    (he:cols=B::bs) (left right:List Symbol) :
    steps (backMachine (fun _=>false))
      ⟨.running (fwdState c 5 0),fromLeft ((gridSymbols cols).reverse++(.mark::.mark::left)) right⟩ (12*cols.length+2) =
      ⟨.running (fwdState (fwdNext B) 5 3),
        fromLeft (.mark::left) (.mark::(gridSymbols cols++right))⟩ := by
  have hs:=back_grid (fun _=>false) cols.reverse c (.mark::.mark::left) right
  rw [List.reverse_reverse,List.length_reverse,no_back_grid,List.reverse_reverse] at hs
  rw [he,finalCarry_reverse_cons] at hs
  rw [steps_add,he,hs]
  exact back_boundary _ _ _ _

#print axioms fwd_boundary
#print axioms back_boundary
#print axioms no_back_column
#print axioms no_back_grid
#print axioms finalCarry_append
#print axioms finalCarry_reverse_cons
#print axioms no_back_origin
end
end PaperI.ConventionalTrack
