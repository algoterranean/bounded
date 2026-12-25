import PNP.TM.Subroutine

/-! Repeat one fixed machine after acceptance and halt accepting when it
rejects. The caller proves that rejection is the intended loop boundary and
that the boundary tape is clean. No head or tape reset is performed. -/
namespace PNP.TM.RepeatUntilReject

def resume (body : TM n) : HaltState → MachineState n
  | .accept => .running body.start
  | .reject => .halted .accept

def machine (body : TM n) : TM n where
  start := body.start
  transition := fun q s =>
    let tr := body.transition q s
    ⟨Subroutine.mapState id (resume body) tr.nextState,tr.write,tr.move⟩

theorem body_transition (body : TM n) (q : Fin n) (s : Symbol) :
    (machine body).transition (id q) s =
      ⟨Subroutine.mapState id (resume body) (body.transition q s).nextState,
        (body.transition q s).write,(body.transition q s).move⟩ := rfl

theorem next (body : TM n) (input output : Tape) (budget : Nat)
    (h : steps body ⟨.running body.start,input⟩ budget=⟨.halted .accept,output⟩) :
    ∃ k, k ≤ budget ∧ steps (machine body) ⟨.running (machine body).start,input⟩ k =
      ⟨.running (machine body).start,output⟩ :=
  Subroutine.bounded_run body (machine body) id (resume body) (body_transition body) _ _ _ .accept h

theorem stop (body : TM n) (input output : Tape) (budget : Nat)
    (h : steps body ⟨.running body.start,input⟩ budget=⟨.halted .reject,output⟩) :
    ∃ k, k ≤ budget ∧ steps (machine body) ⟨.running (machine body).start,input⟩ k =
      ⟨.halted .accept,output⟩ :=
  Subroutine.bounded_run body (machine body) id (resume body) (body_transition body) _ _ _ .reject h

end PNP.TM.RepeatUntilReject
