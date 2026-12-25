import PNP.TM.Subroutine

/-! Run cleanup after either exit of a decision routine. The decision is
retained in finite control; accepting cleanup returns that decision. This
differs from `seq`, which does not run its second routine after rejection. -/

namespace PNP.TM.AfterExit

def decisionEmbed (m : Nat) (q : Fin n) : Fin (n + m + m) := ⟨q.val, by omega⟩

def cleanupEmbed (n : Nat) (result : HaltState) (q : Fin m) : Fin (n + m + m) :=
  match result with
  | .accept => ⟨n + q.val, by omega⟩
  | .reject => ⟨n + m + q.val, by omega⟩

def finish (result : HaltState) : HaltState → MachineState n
  | .accept => .halted result
  | .reject => .halted .reject

def resume (cleanup : TM m) (result : HaltState) : MachineState (n + m + m) :=
  .running (cleanupEmbed n result cleanup.start)

def machine (decision : TM n) (cleanup : TM m) : TM (n + m + m) where
  start := decisionEmbed m decision.start
  transition := fun q s =>
    if h : q.val < n then
      let tr := decision.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState (decisionEmbed m) (resume cleanup) tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < n + m then
      let tr := cleanup.transition ⟨q.val - n, by omega⟩ s
      ⟨Subroutine.mapState (cleanupEmbed n .accept) (finish .accept) tr.nextState, tr.write, tr.move⟩
    else
      let tr := cleanup.transition ⟨q.val - (n + m), by omega⟩ s
      ⟨Subroutine.mapState (cleanupEmbed n .reject) (finish .reject) tr.nextState, tr.write, tr.move⟩

theorem decision_transition (decision : TM n) (cleanup : TM m) (q : Fin n) (s : Symbol) :
    (machine decision cleanup).transition (decisionEmbed m q) s =
      ⟨Subroutine.mapState (decisionEmbed m) (resume cleanup) (decision.transition q s).nextState,
        (decision.transition q s).write, (decision.transition q s).move⟩ := by
  simp [machine, decisionEmbed, q.isLt]

theorem cleanup_transition (decision : TM n) (cleanup : TM m) (result : HaltState)
    (q : Fin m) (s : Symbol) :
    (machine decision cleanup).transition (cleanupEmbed n result q) s =
      ⟨Subroutine.mapState (cleanupEmbed n result) (finish result) (cleanup.transition q s).nextState,
        (cleanup.transition q s).write, (cleanup.transition q s).move⟩ := by
  cases result <;> simp [machine, cleanupEmbed, show ¬ n + q.val < n by omega,
    show n + q.val < n + m by omega, show ¬ n + m + q.val < n by omega,
    show ¬ n + m + q.val < n + m by omega]

theorem run (decision : TM n) (cleanup : TM m) (input middle output : Tape)
    (firstBudget secondBudget : Nat) (result : HaltState)
    (hfirst : steps decision ⟨.running decision.start, input⟩ firstBudget = ⟨.halted result, middle⟩)
    (hsecond : steps cleanup ⟨.running cleanup.start, middle⟩ secondBudget = ⟨.halted .accept, output⟩) :
    ∃ k, k ≤ firstBudget + secondBudget ∧
      steps (machine decision cleanup) ⟨.running (machine decision cleanup).start, input⟩ k =
        ⟨.halted result, output⟩ := by
  obtain ⟨i, hi, ht⟩ := Subroutine.bounded_run decision (machine decision cleanup)
    (decisionEmbed m) (resume cleanup) (decision_transition decision cleanup) input middle firstBudget result hfirst
  obtain ⟨j, hj, hu⟩ := Subroutine.bounded_run cleanup (machine decision cleanup)
    (cleanupEmbed n result) (finish result) (cleanup_transition decision cleanup result)
    middle output secondBudget .accept hsecond
  refine ⟨i + j, by omega, ?_⟩
  rw [steps_add]
  change steps (machine decision cleanup)
    (steps (machine decision cleanup) ⟨.running (decisionEmbed m decision.start), input⟩ i) j = _
  rw [ht]
  exact hu

end PNP.TM.AfterExit
