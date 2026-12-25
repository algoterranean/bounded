import PNP.TM.Subroutine

/-! Run a body only when a Boolean test accepts. Test rejection skips the body
and halts accepting; body rejection is preserved. No tape operation is hidden
in the finite-control dispatch. -/
namespace PNP.TM.WhenAccept

def testState (q : Fin n) : Fin (n+m) := ⟨q.val, by omega⟩
def bodyState (q : Fin m) : Fin (n+m) := ⟨n+q.val, by omega⟩
def testReturn (body : TM m) : HaltState → MachineState (n+m)
  | .accept => .running (bodyState body.start)
  | .reject => .halted .accept
def bodyReturn : HaltState → MachineState (n+m) := .halted

def machine (test : TM n) (body : TM m) : TM (n+m) where
  start := testState test.start
  transition := fun q s =>
    if h : q.val < n then
      let tr := test.transition ⟨q.val,h⟩ s
      ⟨Subroutine.mapState testState (testReturn body) tr.nextState,tr.write,tr.move⟩
    else
      let tr := body.transition ⟨q.val-n, by omega⟩ s
      ⟨Subroutine.mapState bodyState bodyReturn tr.nextState,tr.write,tr.move⟩

theorem test_transition (test : TM n) (body : TM m) (q : Fin n) (s : Symbol) :
    (machine test body).transition (testState q) s =
      ⟨Subroutine.mapState testState (testReturn body) (test.transition q s).nextState,
        (test.transition q s).write,(test.transition q s).move⟩ := by
  simp [machine, testState, q.isLt]

theorem body_transition (test : TM n) (body : TM m) (q : Fin m) (s : Symbol) :
    (machine test body).transition (bodyState q) s =
      ⟨Subroutine.mapState bodyState bodyReturn (body.transition q s).nextState,
        (body.transition q s).write,(body.transition q s).move⟩ := by
  simp [machine, bodyState, show ¬n+q.val<n by omega]

theorem skip (test : TM n) (body : TM m) (input output : Tape) (a : Nat)
    (h : steps test ⟨.running test.start,input⟩ a = ⟨.halted .reject,output⟩) :
    ∃ k, k ≤ a ∧ steps (machine test body) ⟨.running (machine test body).start,input⟩ k = ⟨.halted .accept,output⟩ :=
  Subroutine.bounded_run test (machine test body) testState (testReturn body) (test_transition test body) _ _ _ .reject h

theorem take (test : TM n) (body : TM m) (input middle output : Tape) (a b : Nat) (result : HaltState)
    (ht : steps test ⟨.running test.start,input⟩ a = ⟨.halted .accept,middle⟩)
    (hb : steps body ⟨.running body.start,middle⟩ b = ⟨.halted result,output⟩) :
    ∃ k, k ≤ a+b ∧ steps (machine test body) ⟨.running (machine test body).start,input⟩ k = ⟨.halted result,output⟩ := by
  obtain ⟨i, hi, hr⟩ := Subroutine.bounded_run test (machine test body) testState (testReturn body)
    (test_transition test body) _ _ _ .accept ht
  obtain ⟨j, hj, hs⟩ := Subroutine.bounded_run body (machine test body) bodyState bodyReturn
    (body_transition test body) _ _ _ result hb
  refine ⟨i+j, by omega, ?_⟩
  change steps (machine test body) ⟨.running (testState test.start),input⟩ (i+j) = _
  rw [steps_add, hr]
  exact hs

end PNP.TM.WhenAccept
