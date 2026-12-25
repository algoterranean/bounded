import PNP.TM.Subroutine

/-! Execute cleanup after either halt outcome, retaining the original
decision when cleanup accepts. The two copies of cleanup remember the
decision in finite control. The proof charges both actual executions and
passes the exact intermediate tape, including its head position. -/
namespace PNP.TM.WithCleanup

def sourceState (q : Fin n) : Fin (n + 2 * m) := ⟨q.val, by omega⟩
def acceptState (q : Fin m) : Fin (n + 2 * m) := ⟨n + q.val, by omega⟩
def rejectState (q : Fin m) : Fin (n + 2 * m) := ⟨n + m + q.val, by omega⟩

def cleanupState (result : HaltState) : Fin m → Fin (n + 2 * m) :=
  match result with
  | .accept => acceptState
  | .reject => rejectState

def sourceReturn (cleanup : TM m) (result : HaltState) : MachineState (n + 2 * m) :=
  .running (cleanupState result cleanup.start)

def cleanupReturn (result : HaltState) : HaltState → MachineState (n + 2 * m)
  | .accept => .halted result
  | .reject => .halted .reject

def machine (source : TM n) (cleanup : TM m) : TM (n + 2 * m) where
  start := sourceState source.start
  transition := fun q s =>
    if h : q.val < n then
      let tr := source.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState sourceState (sourceReturn cleanup) tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < n + m then
      let tr := cleanup.transition ⟨q.val - n, by omega⟩ s
      ⟨Subroutine.mapState acceptState (cleanupReturn .accept) tr.nextState, tr.write, tr.move⟩
    else
      let tr := cleanup.transition ⟨q.val - (n + m), by omega⟩ s
      ⟨Subroutine.mapState rejectState (cleanupReturn .reject) tr.nextState, tr.write, tr.move⟩

theorem source_transition (source : TM n) (cleanup : TM m) (q : Fin n) (s : Symbol) :
    (machine source cleanup).transition (sourceState q) s =
      ⟨Subroutine.mapState sourceState (sourceReturn cleanup) (source.transition q s).nextState,
        (source.transition q s).write, (source.transition q s).move⟩ := by
  simp [machine, sourceState, q.isLt]

theorem cleanup_transition (source : TM n) (cleanup : TM m) (result : HaltState) (q : Fin m) (s : Symbol) :
    (machine source cleanup).transition (cleanupState result q) s =
      ⟨Subroutine.mapState (cleanupState result) (cleanupReturn result) (cleanup.transition q s).nextState,
        (cleanup.transition q s).write, (cleanup.transition q s).move⟩ := by
  cases result <;> simp [machine, cleanupState, acceptState, rejectState,
    show ¬ n + q.val < n by omega, show n + q.val < n + m by omega,
    show ¬ n + m + q.val < n by omega, show ¬ n + m + q.val < n + m by omega]

theorem run (source : TM n) (cleanup : TM m) (input middle output : Tape)
    (first second : Nat) (result : HaltState)
    (hs : steps source ⟨.running source.start, input⟩ first = ⟨.halted result, middle⟩)
    (hc : steps cleanup ⟨.running cleanup.start, middle⟩ second = ⟨.halted .accept, output⟩) :
    ∃ t, t ≤ first + second ∧
      steps (machine source cleanup) ⟨.running (machine source cleanup).start, input⟩ t =
        ⟨.halted result, output⟩ := by
  obtain ⟨i, hi, hr⟩ := Subroutine.bounded_run source (machine source cleanup)
    sourceState (sourceReturn cleanup) (source_transition source cleanup) _ _ _ result hs
  obtain ⟨j, hj, ht⟩ := Subroutine.bounded_run cleanup (machine source cleanup)
    (cleanupState result) (cleanupReturn result) (cleanup_transition source cleanup result) _ _ _ .accept hc
  refine ⟨i + j, by omega, ?_⟩
  change steps (machine source cleanup) ⟨.running (sourceState source.start), input⟩ (i + j) = _
  rw [steps_add, hr]
  exact ht

end PNP.TM.WithCleanup
