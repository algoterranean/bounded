import PNP.Intuitionistic.ParserController
import PNP.Intuitionistic.ParserSemantics

/-! Exact cursor movement for the finite CNF tag controller. -/
namespace PNP.Intuitionistic.SATArithmetic.ParserController

open PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.Strings

def cursor (a width : Nat) (before rest : BitString) (index seen : Nat) : Tape :=
  LiteralParser.cursor a width before index (rest.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen)

theorem advance (q : Fin 3480) (next : MachineState 3480) (b : Bool)
    (a width : Nat) (before rest : BitString) (index seen : Nat)
    (ht : machine.transition q (bitToSymbol b) = ⟨next, bitToSymbol b, .right⟩) :
    steps machine ⟨.running q, cursor a width before (b :: rest) index seen⟩ 1 =
      ⟨next, cursor a width (before ++ [b]) rest index seen⟩ := by
  have h := step_right machine q (bitToSymbol b) (bitToSymbol b) next
    ((before.map bitToSymbol).reverse ++ .mark ::
      (((BinaryCounter.bits a width).map bitToSymbol).reverse ++ .mark :: LiteralSetup.frame (AssignmentWord.payloadLength a) index))
    (rest.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen) ht
  simpa only [cursor, LiteralParser.cursor, LiteralIndex.cursor, List.map_cons, List.cons_append,
    List.map_append, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append] using h

theorem stay (q : Fin 3480) (next : MachineState 3480) (tape : Tape)
    (ht : machine.transition q tape.read = ⟨next, tape.read, .stay⟩) :
    steps machine ⟨.running q, tape⟩ 1 = ⟨next, tape⟩ := by
  change TM.step machine ⟨.running q, tape⟩ = _
  simp only [TM.step, ht]
  rfl

theorem end_run (phase : Fin 4) (hphase : phase.val < 3) (clause all openClause : Bool)
    (a width : Nat) (before : BitString) (index seen : Nat) :
    steps machine ⟨.running (controlState phase clause all openClause), cursor a width before [] index seen⟩ 1 =
      ⟨.halted .reject, cursor a width before [] index seen⟩ := by
  apply stay
  change machine.transition (controlState phase clause all openClause) .mark = _
  rw [control_transition]
  have hp : phase.val = 0 ∨ phase.val = 1 ∨ phase.val = 2 := by omega
  rcases hp with hp | hp | hp <;> simp only [controlTransition, hp] <;> rfl

private theorem chain {c d e : Config 3480} {i j : Nat}
    (h : steps machine c i = d) (g : steps machine d j = e) : steps machine c (i + j) = e := by
  rw [steps_add, h, g]

theorem single_run (clause all openClause b : Bool) (a width : Nat) (before : BitString) (seen : Nat) :
    steps machine ⟨.running (controlState 0 clause all openClause), cursor a width before [b] 0 seen⟩ 2 =
      ⟨.halted .reject, cursor a width (before ++ [b]) [] 0 seen⟩ := by
  cases b
  · exact chain (advance _ (.running (controlState 1 clause all openClause)) false a width before [] 0 seen (by
      rw [control_transition]; rfl)) (end_run 1 (by decide) clause all openClause a width _ 0 seen)
  · exact chain (advance _ (.running (controlState 2 clause all openClause)) true a width before [] 0 seen (by
      rw [control_transition]; rfl)) (end_run 2 (by decide) clause all openClause a width _ 0 seen)

theorem clause_tag (clause all openClause : Bool) (a width : Nat) (before rest : BitString) (seen : Nat) :
    steps machine ⟨.running (controlState 0 clause all openClause), cursor a width before (false :: false :: rest) 0 seen⟩ 2 =
      ⟨.running (controlState 0 false (all && clause) false), cursor a width (before ++ [false,false]) rest 0 seen⟩ := by
  have h0 := advance (controlState 0 clause all openClause) (.running (controlState 1 clause all openClause)) false a width before (false :: rest) 0 seen (by
    rw [control_transition]; rfl)
  have h1 := advance (controlState 1 clause all openClause) (.running (controlState 0 false (all && clause) false)) false a width (before ++ [false]) rest 0 seen (by
    rw [control_transition]; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using chain h0 h1

theorem literal_tag (polarity clause all openClause : Bool) (a width : Nat) (before rest : BitString) (seen : Nat) :
    steps machine ⟨.running (controlState 0 clause all openClause),
      cursor a width before (VerifierToken.tag polarity ++ rest) 0 seen⟩ 2 =
      ⟨.running (literalState polarity clause all (LiteralClause.machine polarity clause).start),
        cursor a width (before ++ VerifierToken.tag polarity) rest 0 seen⟩ := by
  cases polarity
  · have h0 := advance (controlState 0 clause all openClause) (.running (controlState 2 clause all openClause)) true a width before (false :: rest) 0 seen (by
      rw [control_transition]; rfl)
    have h1 := advance (controlState 2 clause all openClause) (.running (literalState false clause all (LiteralClause.machine false clause).start)) false
      a width (before ++ [true]) rest 0 seen (by rw [control_transition]; rfl)
    simpa only [VerifierToken.tag, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.cons_append, List.nil_append] using chain h0 h1
  · have h0 := advance (controlState 0 clause all openClause) (.running (controlState 1 clause all openClause)) false a width before (true :: rest) 0 seen (by
      rw [control_transition]; rfl)
    have h1 := advance (controlState 1 clause all openClause) (.running (literalState true clause all (LiteralClause.machine true clause).start)) true
      a width (before ++ [false]) rest 0 seen (by rw [control_transition]; rfl)
    simpa only [VerifierToken.tag, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append] using chain h0 h1

theorem finish_closed (clause all : Bool) (a width : Nat) (before rest : BitString) (seen : Nat) :
    steps machine ⟨.running (controlState 0 clause all false), cursor a width before (true :: true :: rest) 0 seen⟩ 2 =
      ⟨.running (controlState 3 clause all false), cursor a width (before ++ [true,true]) rest 0 seen⟩ := by
  have h0 := advance (controlState 0 clause all false) (.running (controlState 2 clause all false)) true a width before (true :: rest) 0 seen (by
    rw [control_transition]; rfl)
  have h1 := advance (controlState 2 clause all false) (.running (controlState 3 clause all false)) true a width (before ++ [true]) rest 0 seen (by
    rw [control_transition]; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using chain h0 h1

theorem finish_open (clause all : Bool) (a width : Nat) (before rest : BitString) (seen : Nat) :
    steps machine ⟨.running (controlState 0 clause all true), cursor a width before (true :: true :: rest) 0 seen⟩ 2 =
      ⟨.halted .reject, cursor a width (before ++ [true]) (true :: rest) 0 seen⟩ := by
  have h0 := advance (controlState 0 clause all true) (.running (controlState 2 clause all true)) true a width before (true :: rest) 0 seen (by
    rw [control_transition]; rfl)
  have h1 := stay (controlState 2 clause all true) (.halted .reject) (cursor a width (before ++ [true]) (true :: rest) 0 seen) (by
    change machine.transition (controlState 2 clause all true) .one = _
    rw [control_transition]; rfl)
  exact chain h0 h1

theorem finished (clause all : Bool) (a width : Nat) (before rest : BitString) (seen : Nat) :
    steps machine ⟨.running (controlState 3 clause all false), cursor a width before rest 0 seen⟩ 1 =
      ⟨.halted (if all && !clause && rest.isEmpty then .accept else .reject), cursor a width before rest 0 seen⟩ := by
  apply stay
  cases rest with
  | nil =>
      change machine.transition (controlState 3 clause all false) .mark = _
      rw [control_transition]
      simp only [controlTransition, List.isEmpty_nil, Bool.and_true]
      rfl
  | cons b bs =>
      change machine.transition (controlState 3 clause all false) (bitToSymbol b) = _
      rw [control_transition]
      cases b <;> simp only [controlTransition, bitToSymbol, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

end PNP.Intuitionistic.SATArithmetic.ParserController
