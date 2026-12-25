import PNP.TM.Subroutine

/-! Preserve a source's accepting result; on rejection execute a fallback
and return its actual decision. Finite control is the disjoint union of the
two fixed machines. -/
namespace PNP.TM.OnReject

def sourceState (q : Fin n) : Fin (n + m) := ⟨q.val, by omega⟩
def fallbackState (q : Fin m) : Fin (n + m) := ⟨n + q.val, by omega⟩
def sourceReturn (fallback : TM m) : HaltState → MachineState (n + m)
  | .accept => .halted .accept
  | .reject => .running (fallbackState fallback.start)
def fallbackReturn : HaltState → MachineState (n + m) := .halted

def machine (source : TM n) (fallback : TM m) : TM (n + m) where
  start := sourceState source.start
  transition := fun q s =>
    if h : q.val < n then
      let tr := source.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState sourceState (sourceReturn fallback) tr.nextState, tr.write, tr.move⟩
    else
      let tr := fallback.transition ⟨q.val - n, by omega⟩ s
      ⟨Subroutine.mapState fallbackState fallbackReturn tr.nextState, tr.write, tr.move⟩

theorem source_transition (source : TM n) (fallback : TM m) (q : Fin n) (s : Symbol) :
    (machine source fallback).transition (sourceState q) s =
      ⟨Subroutine.mapState sourceState (sourceReturn fallback) (source.transition q s).nextState,
        (source.transition q s).write, (source.transition q s).move⟩ := by
  simp [machine, sourceState, q.isLt]

theorem fallback_transition (source : TM n) (fallback : TM m) (q : Fin m) (s : Symbol) :
    (machine source fallback).transition (fallbackState q) s =
      ⟨Subroutine.mapState fallbackState fallbackReturn (fallback.transition q s).nextState,
        (fallback.transition q s).write, (fallback.transition q s).move⟩ := by
  simp [machine, fallbackState, show ¬ n + q.val < n by omega]

theorem accept (source : TM n) (fallback : TM m) (input output : Tape) (a : Nat)
    (h : steps source ⟨.running source.start, input⟩ a = ⟨.halted .accept, output⟩) :
    ∃ k, k ≤ a ∧ steps (machine source fallback) ⟨.running (machine source fallback).start, input⟩ k =
      ⟨.halted .accept, output⟩ :=
  Subroutine.bounded_run source (machine source fallback) sourceState (sourceReturn fallback)
    (source_transition source fallback) _ _ _ .accept h

theorem reject (source : TM n) (fallback : TM m) (input middle output : Tape) (a b : Nat)
    (h : steps source ⟨.running source.start, input⟩ a = ⟨.halted .reject, middle⟩)
    (g : steps fallback ⟨.running fallback.start, middle⟩ b = ⟨.halted .accept, output⟩) :
    ∃ k, k ≤ a + b ∧ steps (machine source fallback) ⟨.running (machine source fallback).start, input⟩ k =
      ⟨.halted .accept, output⟩ := by
  obtain ⟨i, hi, ht⟩ := Subroutine.bounded_run source (machine source fallback) sourceState (sourceReturn fallback)
    (source_transition source fallback) _ _ _ .reject h
  obtain ⟨j, hj, hu⟩ := Subroutine.bounded_run fallback (machine source fallback) fallbackState fallbackReturn
    (fallback_transition source fallback) _ _ _ .accept g
  exact ⟨i + j, by omega, by change steps _ ⟨.running (sourceState source.start), input⟩ _ = _; rw [steps_add, ht]; exact hu⟩

end PNP.TM.OnReject
