import NativeGeneric2958
namespace A2958
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape
open PaperI.ConventionalTrack PaperI.Native
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
theorem dyn_right_read (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2)) (hs:s.val<C.q) (m:Mem) (o c:Carry)
    (left rest:List Symbol) :
    PNP.TM.step (nativeCaller C G)
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c 0 3 0)),fromRight left (.mark::rest)⟩ =
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o zeroCarry 5 0 1)),fromLeft left (.mark::rest)⟩ := by
  apply step_left
  simp [nativeCaller_old,full_transition,fullAction,Nat.not_le_of_gt hs,liftOld,Subroutine.mapState]

theorem dyn_left_origin (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2)) (m:Mem) (o c:Carry)
    (left right:List Symbol) :
    steps (nativeCaller C G)
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c 5 3 1)),fromLeft (.mark::left) (.mark::right)⟩ 2 =
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m c zeroCarry 0 0 3)),fromRight (.mark::.mark::left) right⟩ := by
  have h0:=step_right (nativeCaller C G) (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c 5 3 1)) .mark .mark
    (.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m c zeroCarry 0 0 2))) left (.mark::right)
    (by simp [nativeCaller_old,full_transition,fullAction,liftOld,Subroutine.mapState])
  have h1:=step_right (nativeCaller C G) (oldIndex (B:=C.q+2) (M:=M) (fullState s m c zeroCarry 0 0 2)) .mark .mark
    (.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m c zeroCarry 0 0 3))) (.mark::left) right
    (by simp [nativeCaller_old,full_transition,fullAction,liftOld,Subroutine.mapState])
  change PNP.TM.step _ (PNP.TM.step _ ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c 5 3 1)),fromRight left (.mark::.mark::right)⟩)=_
  rw [h0,h1]

theorem dyn_right_forward (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2)) (m:Mem) (o c:Carry)
    (left rest:List Symbol) :
    PNP.TM.step (nativeCaller C G)
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c 0 3 3)),fromRight left (.mark::rest)⟩ =
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o zeroCarry 5 0 4)),fromLeft left (.mark::rest)⟩ := by
  apply step_left
  simp [nativeCaller_old,full_transition,fullAction,liftOld,Subroutine.mapState]

theorem dyn_left_backward (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2)) (m:Mem) (o c:Carry)
    (left right:List Symbol) :
    steps (nativeCaller C G)
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c 5 3 4)),fromLeft (.mark::left) (.mark::right)⟩ 2 =
      ⟨.running (growIndex (A:=Fintype.card (FullState C.q)) (nextSource C s m) G.start),
        fromRight (.mark::.mark::left) right⟩ := by
  let d:=nextSource C s m
  have h0:=step_right (nativeCaller C G) (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c 5 3 4)) .mark .mark
    (.running (oldIndex (B:=C.q+2) (M:=M) (fullState d zeroMem zeroCarry zeroCarry 0 0 5))) left (.mark::right)
    (by simp [nativeCaller_old,full_transition,fullAction,d,liftOld,Subroutine.mapState])
  have h1:=step_right (nativeCaller C G) (oldIndex (B:=C.q+2) (M:=M) (fullState d zeroMem zeroCarry zeroCarry 0 0 5)) .mark .mark
    (.running (growIndex (A:=Fintype.card (FullState C.q)) d G.start)) (.mark::left) right
    (by rw [nativeCaller_enter])
  change PNP.TM.step _ (PNP.TM.step _ ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o c 5 3 4)),fromRight left (.mark::.mark::right)⟩)=_
  rw [h0,h1]


theorem dyn_terminal (C:Code) {M:Nat} (G:TM M) (s:Fin (C.q+2)) (hs:C.q≤s.val) (t:Tape) :
    PNP.TM.step (nativeCaller C G) ⟨.running (oldIndex (B:=C.q+2) (M:=M) (readyState C s)),t⟩ =
      ⟨.halted (if s.val=C.q then .accept else .reject),t⟩ := by
  cases t
  simp [readyState,PNP.TM.step,nativeCaller_old,full_transition,fullAction,hs,
    Tape.read,Tape.write,applyMove,liftOld,Subroutine.mapState]


#print axioms dyn_right_read
#print axioms dyn_left_origin
#print axioms dyn_right_forward
#print axioms dyn_left_backward
#print axioms dyn_terminal
end
end A2958
