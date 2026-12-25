import PaperIConventionalDispatcher
import PaperIConventionalTrackCoordinates

/-! Embed exact sweep runs in the same finite machine and provide the
actual one- or two-step control dispatch at both physical grid boundaries.
No tape reset is assumed. -/
namespace PaperI.ConventionalTrack
open PNP.TM PNP.TM.SegmentScan
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1000000

theorem running_embedding {n d:Nat} (src:TM n) (dst:TM d) (embed:Fin n→Fin d)
    (ht:∀ q a next, (src.transition q a).nextState=.running next →
      dst.transition (embed q) a=⟨.running (embed next),(src.transition q a).write,(src.transition q a).move⟩)
    (q r:Fin n) (left right:Tape) (t:Nat)
    (h:steps src ⟨.running q,left⟩ t=⟨.running r,right⟩) :
    steps dst ⟨.running (embed q),left⟩ t=⟨.running (embed r),right⟩ := by
  have he:=Subroutine.steps_running src dst embed ht ⟨.running q,left⟩ t r (by rw [h])
  simpa only [Subroutine.mapConfig,Subroutine.mapState,h] using he

theorem right_read_dispatch (C:Code) (s:Fin (C.q+2)) (hs:s.val<C.q) (m:Mem) (o c:Carry)
    (left rest:List Symbol) :
    PNP.TM.step (fullMachine C)
      ⟨.running (fullState s m o c 0 3 0),fromRight left (.mark::rest)⟩ =
      ⟨.running (fullState s m o zeroCarry 5 0 1),fromLeft left (.mark::rest)⟩ := by
  apply step_left
  simp [full_transition,fullAction,Nat.not_le_of_gt hs]

theorem left_origin_dispatch (C:Code) (s:Fin (C.q+2)) (m:Mem) (o c:Carry)
    (left right:List Symbol) :
    steps (fullMachine C)
      ⟨.running (fullState s m o c 5 3 1),fromLeft (.mark::left) (.mark::right)⟩ 2 =
      ⟨.running (fullState s m c zeroCarry 0 0 3),fromRight (.mark::.mark::left) right⟩ := by
  have h0:=step_right (fullMachine C) (fullState s m o c 5 3 1) .mark .mark
    (.running (fullState s m c zeroCarry 0 0 2)) left (.mark::right)
    (by simp [full_transition,fullAction])
  have h1:=step_right (fullMachine C) (fullState s m c zeroCarry 0 0 2) .mark .mark
    (.running (fullState s m c zeroCarry 0 0 3)) (.mark::left) right
    (by simp [full_transition,fullAction])
  change PNP.TM.step _ (PNP.TM.step _ ⟨.running (fullState s m o c 5 3 1),fromRight left (.mark::.mark::right)⟩)=_
  rw [h0,h1]

theorem right_forward_dispatch (C:Code) (s:Fin (C.q+2)) (m:Mem) (o c:Carry)
    (left rest:List Symbol) :
    PNP.TM.step (fullMachine C)
      ⟨.running (fullState s m o c 0 3 3),fromRight left (.mark::rest)⟩ =
      ⟨.running (fullState s m o zeroCarry 5 0 4),fromLeft left (.mark::rest)⟩ := by
  apply step_left
  simp [full_transition,fullAction]

theorem left_backward_dispatch (C:Code) (s:Fin (C.q+2)) (m:Mem) (o c:Carry)
    (left right:List Symbol) :
    steps (fullMachine C)
      ⟨.running (fullState s m o c 5 3 4),fromLeft (.mark::left) (.mark::right)⟩ 2 =
      ⟨.running (fullState (nextSource C s m) zeroMem zeroCarry zeroCarry 0 0 0),
        fromRight (.mark::.mark::left) right⟩ := by
  let d:=nextSource C s m
  have h0:=step_right (fullMachine C) (fullState s m o c 5 3 4) .mark .mark
    (.running (fullState d zeroMem zeroCarry zeroCarry 0 0 5)) left (.mark::right)
    (by simp [full_transition,fullAction,d])
  have h1:=step_right (fullMachine C) (fullState d zeroMem zeroCarry zeroCarry 0 0 5) .mark .mark
    (.running (fullState d zeroMem zeroCarry zeroCarry 0 0 0)) (.mark::left) right
    (by simp [full_transition,fullAction])
  change PNP.TM.step _ (PNP.TM.step _ ⟨.running (fullState s m o c 5 3 4),fromRight left (.mark::.mark::right)⟩)=_
  rw [h0,h1]

theorem fwd_grid_boundary (A:ForwardPlan) (c:Carry) (cols:List Column) (left rest:List Symbol) :
    steps (fwdMachine A) ⟨.running (fwdState c 0 0),fromRight left (gridSymbols cols++(.mark::rest))⟩
      (12*cols.length+1) =
      ⟨.running (fwdState (finalCarry c cols) 0 3),fromRight ((gridSymbols (forwardGrid A c cols)).reverse++left) (.mark::rest)⟩ := by
  rw [steps_add,fwd_grid]
  exact fwd_boundary _ _ _ _

theorem back_grid_boundary (L:Carry) (c:Carry) (cols:List Column) (left right:List Symbol) :
    steps (backMachine L) ⟨.running (fwdState c 5 0),fromLeft ((gridSymbols cols).reverse++(.mark::.mark::left)) right⟩
      (12*cols.length+2) =
      ⟨.running (fwdState (finalCarry c cols.reverse) 5 3),
        fromLeft (.mark::left) (.mark::(gridSymbols (backwardGrid L c cols.reverse).reverse++right))⟩ := by
  have h:=back_grid L cols.reverse c (.mark::.mark::left) right
  rw [List.reverse_reverse,List.length_reverse] at h
  rw [steps_add,h]
  exact back_boundary _ _ _ _

#print axioms running_embedding
#print axioms right_read_dispatch
#print axioms left_origin_dispatch
#print axioms right_forward_dispatch
#print axioms left_backward_dispatch
#print axioms fwd_grid_boundary
#print axioms back_grid_boundary
end
end PaperI.ConventionalTrack
