import PNP.TM.Subroutine

/-! A guarded Boolean subroutine with three distinct running return ports.
Guard rejection is invalid input; test rejection is a valid false value.
Every branch executes cleanup. The ports halt on their next transition,
so a caller can replace those transitions using `Subroutine.steps_running`.
No tape operation or additional decision procedure is hidden in dispatch. -/
namespace PNP.TM.GuardedChoice

inductive Result where
  | invalid
  | value (truth : Bool)
  deriving DecidableEq, Repr

def size (n m k : Nat) : Nat := n + m + 3 * k + 3
def guardState (q : Fin n) : Fin (size n m k) := ⟨q.val, by unfold size; omega⟩
def testState (q : Fin m) : Fin (size n m k) := ⟨n + q.val, by unfold size; omega⟩
def cleanupState (result : Result) (q : Fin k) : Fin (size n m k) :=
  match result with
  | .invalid => ⟨n + m + q.val, by unfold size; omega⟩
  | .value false => ⟨n + m + k + q.val, by unfold size; omega⟩
  | .value true => ⟨n + m + 2 * k + q.val, by unfold size; omega⟩
def exitState (result : Result) : Fin (size n m k) :=
  match result with
  | .invalid => ⟨n + m + 3 * k, by unfold size; omega⟩
  | .value false => ⟨n + m + 3 * k + 1, by unfold size; omega⟩
  | .value true => ⟨n + m + 3 * k + 2, by unfold size; omega⟩

def truth (result : HaltState) : Bool := match result with
  | .accept => true
  | .reject => false
def guardReturn (test : TM m) (cleanup : TM k) : HaltState → MachineState (size n m k)
  | .accept => .running (testState test.start)
  | .reject => .running (cleanupState .invalid cleanup.start)
def testReturn (cleanup : TM k) (result : HaltState) : MachineState (size n m k) :=
  .running (cleanupState (.value (truth result)) cleanup.start)
def cleanupReturn (result : Result) : HaltState → MachineState (size n m k)
  | .accept => .running (exitState result)
  | .reject => .running (exitState .invalid)

def machine (guard : TM n) (test : TM m) (cleanup : TM k) : TM (size n m k) where
  start := guardState guard.start
  transition := fun q s =>
    if h : q.val < n then
      let tr := guard.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState guardState (guardReturn test cleanup) tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < n + m then
      let tr := test.transition ⟨q.val - n, by omega⟩ s
      ⟨Subroutine.mapState testState (testReturn cleanup) tr.nextState, tr.write, tr.move⟩
    else if h'' : q.val < n + m + k then
      let tr := cleanup.transition ⟨q.val - (n + m), by omega⟩ s
      ⟨Subroutine.mapState (cleanupState .invalid) (cleanupReturn .invalid) tr.nextState, tr.write, tr.move⟩
    else if h''' : q.val < n + m + 2 * k then
      let tr := cleanup.transition ⟨q.val - (n + m + k), by omega⟩ s
      ⟨Subroutine.mapState (cleanupState (.value false)) (cleanupReturn (.value false)) tr.nextState, tr.write, tr.move⟩
    else if h'''' : q.val < n + m + 3 * k then
      let tr := cleanup.transition ⟨q.val - (n + m + 2 * k), by omega⟩ s
      ⟨Subroutine.mapState (cleanupState (.value true)) (cleanupReturn (.value true)) tr.nextState, tr.write, tr.move⟩
    else ⟨.halted .reject, s, .stay⟩

theorem guard_transition (guard : TM n) (test : TM m) (cleanup : TM k) (q : Fin n) (s : Symbol) :
    (machine guard test cleanup).transition (guardState q) s =
      ⟨Subroutine.mapState guardState (guardReturn test cleanup) (guard.transition q s).nextState,
        (guard.transition q s).write, (guard.transition q s).move⟩ := by
  simp [machine, guardState, q.isLt]

theorem test_transition (guard : TM n) (test : TM m) (cleanup : TM k) (q : Fin m) (s : Symbol) :
    (machine guard test cleanup).transition (testState q) s =
      ⟨Subroutine.mapState testState (testReturn cleanup) (test.transition q s).nextState,
        (test.transition q s).write, (test.transition q s).move⟩ := by
  simp [machine, testState, show ¬ n + q.val < n by omega, show n + q.val < n + m by omega]

theorem cleanup_transition (guard : TM n) (test : TM m) (cleanup : TM k)
    (result : Result) (q : Fin k) (s : Symbol) :
    (machine guard test cleanup).transition (cleanupState result q) s =
      ⟨Subroutine.mapState (cleanupState result) (cleanupReturn result) (cleanup.transition q s).nextState,
        (cleanup.transition q s).write, (cleanup.transition q s).move⟩ := by
  cases result with
  | invalid =>
      simp [machine, cleanupState, show ¬ n + m + q.val < n by omega,
        show ¬ n + m + q.val < n + m by omega, show n + m + q.val < n + m + k by omega]
  | value b =>
      cases b
      · simp [machine, cleanupState, show ¬ n + m + k + q.val < n by omega,
          show ¬ n + m + k + q.val < n + m by omega, show ¬ n + m + k + q.val < n + m + k by omega,
          show n + m + k + q.val < n + m + 2 * k by omega]
      · simp [machine, cleanupState, show ¬ n + m + 2 * k + q.val < n by omega,
          show ¬ n + m + 2 * k + q.val < n + m by omega, show ¬ n + m + 2 * k + q.val < n + m + k by omega,
          show ¬ n + m + 2 * k + q.val < n + m + 2 * k by omega,
          show n + m + 2 * k + q.val < n + m + 3 * k by omega]

theorem exit_transition (guard : TM n) (test : TM m) (cleanup : TM k) (result : Result) (s : Symbol) :
    (machine guard test cleanup).transition (exitState result) s = ⟨.halted .reject, s, .stay⟩ := by
  cases result with
  | invalid => simp [machine, exitState, show ¬ n + m + 3 * k < n by omega,
      show ¬ n + m + 3 * k < n + m by omega, show ¬ n + m + 3 * k < n + m + k by omega,
      show ¬ n + m + 3 * k < n + m + 2 * k by omega]
  | value b =>
      cases b <;> simp only [machine, exitState]
      all_goals repeat rw [dif_neg (by omega)]

theorem valid (guard : TM n) (test : TM m) (cleanup : TM k) (input middle checked output : Tape)
    (first second third : Nat) (result : HaltState)
    (hg : steps guard ⟨.running guard.start, input⟩ first = ⟨.halted .accept, middle⟩)
    (ht : steps test ⟨.running test.start, middle⟩ second = ⟨.halted result, checked⟩)
    (hc : steps cleanup ⟨.running cleanup.start, checked⟩ third = ⟨.halted .accept, output⟩) :
    ∃ t, t ≤ first + second + third ∧
      steps (machine guard test cleanup) ⟨.running (machine guard test cleanup).start, input⟩ t =
        ⟨.running (exitState (.value (truth result))), output⟩ := by
  obtain ⟨i, hi, hr⟩ := Subroutine.bounded_run guard (machine guard test cleanup)
    guardState (guardReturn test cleanup) (guard_transition guard test cleanup) _ _ _ .accept hg
  obtain ⟨j, hj, hs⟩ := Subroutine.bounded_run test (machine guard test cleanup)
    testState (testReturn cleanup) (test_transition guard test cleanup) _ _ _ result ht
  obtain ⟨l, hl, hu⟩ := Subroutine.bounded_run cleanup (machine guard test cleanup)
    (cleanupState (.value (truth result))) (cleanupReturn (.value (truth result)))
    (cleanup_transition guard test cleanup (.value (truth result))) _ _ _ .accept hc
  refine ⟨i + j + l, by omega, ?_⟩
  change steps (machine guard test cleanup) ⟨.running (guardState guard.start), input⟩ (i + j + l) = _
  rw [steps_add, steps_add, hr]
  change steps (machine guard test cleanup)
    (steps (machine guard test cleanup) ⟨.running (testState test.start), middle⟩ j) l = _
  rw [hs]
  exact hu

theorem invalid (guard : TM n) (test : TM m) (cleanup : TM k) (input middle output : Tape)
    (first second : Nat)
    (hg : steps guard ⟨.running guard.start, input⟩ first = ⟨.halted .reject, middle⟩)
    (hc : steps cleanup ⟨.running cleanup.start, middle⟩ second = ⟨.halted .accept, output⟩) :
    ∃ t, t ≤ first + second ∧
      steps (machine guard test cleanup) ⟨.running (machine guard test cleanup).start, input⟩ t =
        ⟨.running (exitState .invalid), output⟩ := by
  obtain ⟨i, hi, hr⟩ := Subroutine.bounded_run guard (machine guard test cleanup)
    guardState (guardReturn test cleanup) (guard_transition guard test cleanup) _ _ _ .reject hg
  obtain ⟨j, hj, hs⟩ := Subroutine.bounded_run cleanup (machine guard test cleanup)
    (cleanupState .invalid) (cleanupReturn .invalid) (cleanup_transition guard test cleanup .invalid) _ _ _ .accept hc
  refine ⟨i + j, by omega, ?_⟩
  change steps (machine guard test cleanup) ⟨.running (guardState guard.start), input⟩ (i + j) = _
  rw [steps_add, hr]
  exact hs

end PNP.TM.GuardedChoice
