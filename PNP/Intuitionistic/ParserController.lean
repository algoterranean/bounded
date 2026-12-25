import PNP.Intuitionistic.LiteralClause
import PNP.TM.ParserCleanup

/-! The finite controller for the frozen two-bit CNF tags. Clause truth,
previous-clause truth and whether a clause is open are finite-control bits.
Eight copies of the existing literal routine remember its polarity, old
clause bit and previous-clause bit. No semantic parser is a TM primitive. -/
namespace PNP.Intuitionistic.SATArithmetic.ParserController

open PNP.TM PNP.TM.Tape PNP.Strings

set_option maxRecDepth 5000

def flags (clause all openClause : Bool) : Nat := clause.toNat + 2 * all.toNat + 4 * openClause.toNat
theorem flags_lt (clause all openClause : Bool) : flags clause all openClause < 8 := by
  cases clause <;> cases all <;> cases openClause <;> decide

def controlState (phase : Fin 4) (clause all openClause : Bool) : Fin 3480 :=
  ⟨phase.val + 4 * flags clause all openClause, by have := flags_lt clause all openClause; omega⟩
def literalState (polarity clause all : Bool) (q : Fin 431) : Fin 3480 :=
  ⟨32 + (q.val + 431 * flags polarity clause all), by have := flags_lt polarity clause all; omega⟩

def controlTransition (phase : Nat) (clause all openClause : Bool) (s : Symbol) : Transition 3480 :=
  match phase, s with
  | 0, .zero => ⟨.running (controlState 1 clause all openClause), s, .right⟩
  | 0, .one => ⟨.running (controlState 2 clause all openClause), s, .right⟩
  | 1, .zero => ⟨.running (controlState 0 false (all && clause) false), s, .right⟩
  | 1, .one => ⟨.running (literalState true clause all (LiteralClause.machine true clause).start), s, .right⟩
  | 2, .zero => ⟨.running (literalState false clause all (LiteralClause.machine false clause).start), s, .right⟩
  | 2, .one =>
      if openClause then ⟨.halted .reject, s, .stay⟩
      else ⟨.running (controlState 3 clause all false), s, .right⟩
  | 3, .mark => ⟨.halted (if all && !clause then .accept else .reject), s, .stay⟩
  | _, _ => ⟨.halted .reject, s, .stay⟩

def literalReturn (all : Bool) : LiteralClause.Result → MachineState 3480
  | .malformed | .unterminated => .halted .reject
  | .clause clause => .running (controlState 0 clause all true)

def literalTransition (polarity clause all : Bool) (q : Fin 431) (s : Symbol) : Transition 3480 :=
  match q.val with
  | 427 | 428 => ⟨.halted .reject, s, .stay⟩
  | 429 => ⟨.running (controlState 0 false all true), s, .stay⟩
  | 430 => ⟨.running (controlState 0 true all true), s, .stay⟩
  | _ =>
      let tr := (LiteralClause.machine polarity clause).transition q s
      ⟨Subroutine.mapState (literalState polarity clause all) MachineState.halted tr.nextState, tr.write, tr.move⟩

def machine : TM 3480 where
  start := controlState 0 false true false
  transition := fun q s =>
    if q.val < 32 then
      let f := q.val / 4
      controlTransition (q.val % 4) (f % 2 == 1) (f / 2 % 2 == 1) (f / 4 == 1) s
    else
      let f := (q.val - 32) / 431
      literalTransition (f % 2 == 1) (f / 2 % 2 == 1) (f / 4 == 1)
        ⟨(q.val - 32) % 431, Nat.mod_lt _ (by decide)⟩ s

theorem control_transition (phase : Fin 4) (clause all openClause : Bool) (s : Symbol) :
    machine.transition (controlState phase clause all openClause) s =
      controlTransition phase.val clause all openClause s := by
  have hlt : phase.val + 4 * flags clause all openClause < 32 := by
    have := flags_lt clause all openClause; omega
  simp only [machine, controlState, hlt, ↓reduceIte, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt phase.isLt, Nat.add_mul_div_left _ _ (by decide : 0 < 4),
    Nat.div_eq_of_lt phase.isLt, Nat.zero_add]
  cases clause <;> cases all <;> cases openClause <;> rfl

theorem literal_transition (polarity clause all : Bool) (q : Fin 431) (s : Symbol) :
    machine.transition (literalState polarity clause all q) s = literalTransition polarity clause all q s := by
  simp only [machine, literalState, show ¬ 32 + (q.val + 431 * flags polarity clause all) < 32 by omega,
    ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt,
    Nat.add_mul_div_left _ _ (by decide : 0 < 431), Nat.div_eq_of_lt q.isLt, Nat.zero_add]
  cases polarity <;> cases clause <;> cases all <;> rfl

theorem literal_running (polarity clause all : Bool) (q next : Fin 431) (s : Symbol)
    (hn : ((LiteralClause.machine polarity clause).transition q s).nextState = .running next) :
    machine.transition (literalState polarity clause all q) s =
      ⟨.running (literalState polarity clause all next), ((LiteralClause.machine polarity clause).transition q s).write,
        ((LiteralClause.machine polarity clause).transition q s).move⟩ := by
  have hnot (result : LiteralClause.Result) : q ≠ LiteralClause.exitState result := by
    intro he
    rw [he, LiteralClause.exit_transition] at hn
    cases hn
  have h427 : q.val ≠ 427 := fun h => hnot .malformed (Fin.ext h)
  have h428 : q.val ≠ 428 := fun h => hnot .unterminated (Fin.ext h)
  have h429 : q.val ≠ 429 := fun h => hnot (.clause false) (Fin.ext h)
  have h430 : q.val ≠ 430 := fun h => hnot (.clause true) (Fin.ext h)
  rw [literal_transition]
  simp only [literalTransition, hn, Subroutine.mapState]

theorem literal_exit (polarity clause all : Bool) (result : LiteralClause.Result) (s : Symbol) :
    machine.transition (literalState polarity clause all (LiteralClause.exitState result)) s =
      ⟨literalReturn all result, s, .stay⟩ := by
  rw [literal_transition]
  cases result with
  | malformed => rfl
  | unterminated => rfl
  | clause b => cases b <;> rfl

theorem literal_exit_step (polarity clause all : Bool) (result : LiteralClause.Result) (tape : Tape) :
    steps machine ⟨.running (literalState polarity clause all (LiteralClause.exitState result)), tape⟩ 1 =
      ⟨literalReturn all result, tape⟩ := by
  change TM.step machine ⟨.running (literalState polarity clause all (LiteralClause.exitState result)), tape⟩ = _
  simp only [TM.step, literal_exit]
  rfl

theorem literal_run (polarity clause all : Bool) (input output : Tape) (t : Nat) (result : LiteralClause.Result)
    (hr : steps (LiteralClause.machine polarity clause)
      ⟨.running (LiteralClause.machine polarity clause).start, input⟩ t =
      ⟨.running (LiteralClause.exitState result), output⟩) :
    steps machine ⟨.running (literalState polarity clause all (LiteralClause.machine polarity clause).start), input⟩
      (t + 1) = ⟨literalReturn all result, output⟩ := by
  have h := Subroutine.steps_running (LiteralClause.machine polarity clause) machine (literalState polarity clause all)
    (fun q s next hn => literal_running polarity clause all q next s hn) _ t _ (congrArg Config.state hr)
  simp only [hr, Subroutine.mapConfig, Subroutine.mapState] at h
  rw [steps_add, h]
  exact literal_exit_step polarity clause all result output

end PNP.Intuitionistic.SATArithmetic.ParserController
