import PNP.TM.Subroutine

/-! Preserve acceptance; on rejection run a physical cleanup and retain the
reject decision. This allows a caller to recognize a cleaned loop boundary. -/
namespace PNP.TM.RejectCleanup

def sourceState (q : Fin n) : Fin (n+m) := ⟨q.val,by omega⟩
def cleanupState (q : Fin m) : Fin (n+m) := ⟨n+q.val,by omega⟩
def sourceReturn (cleanup : TM m) : HaltState → MachineState (n+m)
  | .accept => .halted .accept
  | .reject => .running (cleanupState cleanup.start)
def cleanupReturn : HaltState → MachineState (n+m) := fun _ => .halted .reject

def machine (source : TM n) (cleanup : TM m) : TM (n+m) where
  start := sourceState source.start
  transition := fun q s =>
    if h : q.val<n then
      let tr := source.transition ⟨q.val,h⟩ s
      ⟨Subroutine.mapState sourceState (sourceReturn cleanup) tr.nextState,tr.write,tr.move⟩
    else
      let tr := cleanup.transition ⟨q.val-n,by omega⟩ s
      ⟨Subroutine.mapState cleanupState cleanupReturn tr.nextState,tr.write,tr.move⟩

theorem source_transition (source : TM n) (cleanup : TM m) (q : Fin n) (s : Symbol) :
    (machine source cleanup).transition (sourceState q) s =
      ⟨Subroutine.mapState sourceState (sourceReturn cleanup) (source.transition q s).nextState,
        (source.transition q s).write,(source.transition q s).move⟩ := by
  simp [machine,sourceState,q.isLt]

theorem cleanup_transition (source : TM n) (cleanup : TM m) (q : Fin m) (s : Symbol) :
    (machine source cleanup).transition (cleanupState q) s =
      ⟨Subroutine.mapState cleanupState cleanupReturn (cleanup.transition q s).nextState,
        (cleanup.transition q s).write,(cleanup.transition q s).move⟩ := by
  simp [machine,cleanupState,show ¬ n+q.val<n by omega]

theorem accept (source : TM n) (cleanup : TM m) (input output : Tape) (a : Nat)
    (h : steps source ⟨.running source.start,input⟩ a=⟨.halted .accept,output⟩) :
    ∃ k, k ≤ a ∧ steps (machine source cleanup) ⟨.running (machine source cleanup).start,input⟩ k =
      ⟨.halted .accept,output⟩ :=
  Subroutine.bounded_run source (machine source cleanup) sourceState (sourceReturn cleanup)
    (source_transition source cleanup) _ _ _ .accept h

theorem reject (source : TM n) (cleanup : TM m) (input middle output : Tape) (a b : Nat)
    (h : steps source ⟨.running source.start,input⟩ a=⟨.halted .reject,middle⟩)
    (g : steps cleanup ⟨.running cleanup.start,middle⟩ b=⟨.halted .accept,output⟩) :
    ∃ k, k ≤ a+b ∧ steps (machine source cleanup) ⟨.running (machine source cleanup).start,input⟩ k =
      ⟨.halted .reject,output⟩ := by
  obtain ⟨i,hi,ht⟩ := Subroutine.bounded_run source (machine source cleanup) sourceState (sourceReturn cleanup)
    (source_transition source cleanup) _ _ _ .reject h
  obtain ⟨j,hj,hu⟩ := Subroutine.bounded_run cleanup (machine source cleanup) cleanupState cleanupReturn
    (cleanup_transition source cleanup) _ _ _ .accept g
  exact ⟨i+j,by omega,by change steps _ ⟨.running (sourceState source.start),input⟩ _ = _; rw [steps_add,ht]; exact hu⟩

end PNP.TM.RejectCleanup
