import PNP.Intuitionistic.LiteralDecision
import PNP.Intuitionistic.VerifierToken

/-! Read a formula-supplied unary index, validate it, evaluate either
polarity, and update the clause bit held in finite control. Four running
ports distinguish a completed malformed token, a missing terminator, and
the two new clause bits. All completed-token paths clear j and restore the
formula cursor. Unterminated input retains its exposed abort workspace. -/
namespace PNP.Intuitionistic.SATArithmetic.LiteralClause

open PNP.TM PNP.TM.Tape PNP.Strings

set_option maxRecDepth 5000

inductive Result where
  | malformed
  | unterminated
  | clause (satisfied : Bool)
  deriving DecidableEq, Repr

def prepareState (q : Fin 17) : Fin 431 := ⟨q.val, by omega⟩
def decisionState (q : Fin 410) : Fin 431 := ⟨17 + q.val, by omega⟩
def exitState : Result → Fin 431
  | .malformed => 427
  | .unterminated => 428
  | .clause false => 429
  | .clause true => 430

def dispatch (clause : Bool) : GuardedChoice.Result → Result
  | .invalid => .malformed
  | .value truth => .clause (clause || truth)

def prepareReturn (polarity : Bool) : HaltState → MachineState 431
  | .accept => .running (decisionState (LiteralDecision.machine polarity).start)
  | .reject => .running (exitState .unterminated)

def machine (polarity clause : Bool) : TM 431 where
  start := prepareState LiteralToken.prepare.start
  transition := fun q s =>
    if h : q.val < 17 then
      let tr := LiteralToken.prepare.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState prepareState (prepareReturn polarity) tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < 424 then
      let tr := (LiteralDecision.machine polarity).transition ⟨q.val - 17, by omega⟩ s
      ⟨Subroutine.mapState decisionState MachineState.halted tr.nextState, tr.write, tr.move⟩
    else if q.val = 424 then ⟨.running (exitState .malformed), s, .stay⟩
    else if q.val = 425 then ⟨.running (exitState (.clause clause)), s, .stay⟩
    else if q.val = 426 then ⟨.running (exitState (.clause true)), s, .stay⟩
    else ⟨.halted .reject, s, .stay⟩

theorem prepare_transition (polarity clause : Bool) (q : Fin 17) (s : Symbol) :
    (machine polarity clause).transition (prepareState q) s =
      ⟨Subroutine.mapState prepareState (prepareReturn polarity) (LiteralToken.prepare.transition q s).nextState,
        (LiteralToken.prepare.transition q s).write, (LiteralToken.prepare.transition q s).move⟩ := by
  simp [machine, prepareState, q.isLt]

theorem decision_running (polarity clause : Bool) (q next : Fin 410) (s : Symbol)
    (hn : ((LiteralDecision.machine polarity).transition q s).nextState = .running next) :
    (machine polarity clause).transition (decisionState q) s =
      ⟨.running (decisionState next), ((LiteralDecision.machine polarity).transition q s).write,
        ((LiteralDecision.machine polarity).transition q s).move⟩ := by
  by_cases hq : q.val < 407
  · simp only [machine, decisionState, show ¬ 17 + q.val < 17 by omega, ↓reduceDIte,
      show 17 + q.val < 424 by omega, Nat.add_sub_cancel_left]
    rw [hn]
    simp only [Subroutine.mapState, decisionState]
  · have hports : q = GuardedChoice.exitState (n := 140) (m := 231) (k := 12) .invalid ∨
        q = GuardedChoice.exitState (n := 140) (m := 231) (k := 12) (.value false) ∨
        q = GuardedChoice.exitState (n := 140) (m := 231) (k := 12) (.value true) := by
      have hvals : q.val = 407 ∨ q.val = 408 ∨ q.val = 409 := by omega
      rcases hvals with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hports with rfl | rfl | rfl <;>
      simp only [LiteralDecision.machine, GuardedChoice.exit_transition] at hn <;> cases hn

theorem dispatch_transition (polarity clause : Bool) (result : GuardedChoice.Result) (s : Symbol) :
    (machine polarity clause).transition
      (decisionState (GuardedChoice.exitState (n := 140) (m := 231) (k := 12) result)) s =
        ⟨.running (exitState (dispatch clause result)), s, .stay⟩ := by
  cases result with
  | invalid => rfl
  | value b => cases b <;> cases clause <;> rfl

theorem dispatch_step (polarity clause : Bool) (result : GuardedChoice.Result) (tape : Tape) :
    steps (machine polarity clause)
      ⟨.running (decisionState (GuardedChoice.exitState (n := 140) (m := 231) (k := 12) result)), tape⟩ 1 =
        ⟨.running (exitState (dispatch clause result)), tape⟩ := by
  change TM.step (machine polarity clause)
    ⟨.running (decisionState (GuardedChoice.exitState (n := 140) (m := 231) (k := 12) result)), tape⟩ = _
  simp only [TM.step, dispatch_transition]
  rfl

theorem exit_transition (polarity clause : Bool) (result : Result) (s : Symbol) :
    (machine polarity clause).transition (exitState result) s = ⟨.halted .reject, s, .stay⟩ := by
  cases result with
  | malformed => rfl
  | unterminated => rfl
  | clause b => cases b <;> rfl

def time (length index seen width before after : Nat) : Nat :=
  FirstOccurrenceParser.time length index seen width before after + LiteralLookup.time length index +
    2 * length + 2 * index + 9 + (width + before + index + 3) + 1

theorem run (polarity clause : Bool) {a width : Nat} (hw : a < 2 ^ width)
    (before after : BitString) (index seen : Nat) :
    ∃ t output, t ≤ time (AssignmentWord.payloadLength a) index seen width before.length after.length ∧
      steps (machine polarity clause) ⟨.running (machine polarity clause).start,
        LiteralParser.cursor a width before 0
          (List.replicate index .one ++ .zero :: (after.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen))⟩ t =
        ⟨.running (exitState (dispatch clause (LiteralDecision.result polarity a index seen))), output⟩ ∧
      TapeEquiv output (LiteralParser.cursor a width (before ++ PrefixCode.encodeNat index) 0
        (after.map bitToSymbol ++ .mark :: SeenCounter.field 0
          (FirstOccurrenceParser.updated (AssignmentWord.payloadLength a) index seen))) := by
  obtain ⟨i, hi, hp⟩ := LiteralToken.prepare_run (BinaryCounter.bits a width) before
    (AssignmentWord.payloadLength a) index (after.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen)
  rw [← LiteralDecision.prepared_eq] at hp
  obtain ⟨j, output, hj, hd, he⟩ := LiteralDecision.run polarity hw (before ++ List.replicate index true) after index seen
  obtain ⟨l, hl, hprep⟩ := Subroutine.bounded_run LiteralToken.prepare (machine polarity clause)
    prepareState (prepareReturn polarity) (prepare_transition polarity clause) _ _ _ .accept hp
  have hlift := Subroutine.steps_running (LiteralDecision.machine polarity) (machine polarity clause) decisionState
    (fun q s next hn => decision_running polarity clause q next s hn) _ j _ (congrArg Config.state hd)
  simp only [hd, Subroutine.mapConfig, Subroutine.mapState] at hlift
  refine ⟨l + j + 1, output, ?_, ?_, ?_⟩
  · simp only [BinaryCounter.bits_length, List.length_append, List.length_replicate] at hi hj
    unfold time FirstOccurrenceParser.time LiteralDecision.time at *
    omega
  · change steps (machine polarity clause) ⟨.running (prepareState LiteralToken.prepare.start), _⟩ (l + j + 1) = _
    rw [steps_add, steps_add]
    unfold LiteralParser.cursor
    rw [hprep]
    change steps (machine polarity clause)
      (steps (machine polarity clause) ⟨.running (decisionState (LiteralDecision.machine polarity).start), _⟩ j) 1 = _
    rw [hlift]
    exact dispatch_step polarity clause _ output
  · simpa only [PrefixCode.encodeNat, List.append_assoc] using he

theorem time_bound {length index seen width before after bound : Nat}
    (hm : length ≤ bound) (hs : seen ≤ bound) (hw : width ≤ bound)
    (hf : before + index + 1 + after ≤ bound) :
    time length index seen width before after ≤ 300 * (bound + 1) * (bound + 1) := by
  have hj : index ≤ bound := by omega
  have h1 := FirstOccurrenceParser.time_bound hm hs hw hf
  have h2 := LiteralLookup.time_bound hm hj
  unfold time
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at h1 h2 ⊢
  omega

theorem bounded_run (polarity clause : Bool) {a width bound : Nat} (hw : a < 2 ^ width)
    (before after : BitString) (index seen : Nat) (hwidth : width ≤ bound) (hseen : seen ≤ bound)
    (hformula : before.length + index + 1 + after.length ≤ bound) :
    ∃ t output, t ≤ 300 * (bound + 1) * (bound + 1) ∧
      steps (machine polarity clause) ⟨.running (machine polarity clause).start,
        LiteralParser.cursor a width before 0
          (List.replicate index .one ++ .zero :: (after.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen))⟩ t =
        ⟨.running (exitState (dispatch clause (LiteralDecision.result polarity a index seen))), output⟩ ∧
      TapeEquiv output (LiteralParser.cursor a width (before ++ PrefixCode.encodeNat index) 0
        (after.map bitToSymbol ++ .mark :: SeenCounter.field 0
          (FirstOccurrenceParser.updated (AssignmentWord.payloadLength a) index seen))) := by
  have hl := bitLength_le_of_lt_pow hw
  obtain ⟨t, output, ht, hr, he⟩ := run polarity clause hw before after index seen
  exact ⟨t, output, Nat.le_trans ht (time_bound (by unfold AssignmentWord.payloadLength; omega)
    hseen hwidth hformula), hr, he⟩

theorem unterminated (polarity clause : Bool) (a width : Nat) (before source : BitString)
    (hp : PrefixCode.parseNat source = none) (seen : Nat) :
    ∃ t, t ≤ LiteralIndex.time before.length width (AssignmentWord.payloadLength a) 0 source.length ∧
      steps (machine polarity clause) ⟨.running (machine polarity clause).start,
        LiteralParser.cursor a width before 0 (source.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen)⟩ t =
        ⟨.running (exitState .unterminated),
          LiteralParser.cursor a width (before ++ source) source.length (.mark :: SeenCounter.field 0 seen)⟩ := by
  have he := (PrefixCode.parseNat_none_iff source).mp hp
  obtain ⟨i, hi, hr⟩ := LiteralIndex.run source.length (BinaryCounter.bits a width) before
    (AssignmentWord.payloadLength a) 0 .mark (Or.inr (Or.inl rfl)) (SeenCounter.field 0 seen)
  simp only [Nat.zero_add, reduceCtorEq, ↓reduceIte, BinaryCounter.bits_length] at hi hr
  obtain ⟨j, hj, hs⟩ := seq_bounded_reject LiteralIndex.machine LiteralToken.seek _ _ i hr
  obtain ⟨t, ht, hf⟩ := Subroutine.bounded_run LiteralToken.prepare (machine polarity clause)
    prepareState (prepareReturn polarity) (prepare_transition polarity clause) _ _ _ .reject hs
  refine ⟨t, by omega, ?_⟩
  have hm := congrArg (List.map bitToSymbol) he
  simp only [List.map_replicate, bitToSymbol] at hm
  rw [hm]
  simpa only [LiteralParser.cursor, ← he] using hf

theorem dispatch_eq (polarity clause : Bool) (a index seen : Nat) :
    dispatch clause (LiteralDecision.result polarity a index seen) =
      if index ≤ seen ∧ index < AssignmentWord.payloadLength a then
        .clause (decide (nextClause (if polarity then 3 else 4) a (AssignmentWord.payloadLength a) index
          (if clause then 1 else 0) = 1))
      else .malformed := by
  have h := LiteralDecision.clauseResult_eq polarity clause a index seen
  unfold LiteralDecision.result at *
  by_cases hv : index ≤ seen ∧ index < AssignmentWord.payloadLength a
  · simp only [hv, LiteralDecision.clauseResult] at h ⊢
    exact congrArg Result.clause (Option.some.inj h)
  · simp only [hv, ↓reduceIte, dispatch]

def fromParser : Option ParserState → Result
  | none => .malformed
  | some s => .clause (decide (s.clauseOK = 1))

/-- The literal component's actual dispatch is the clause result of the
frozen parser's bit-by-bit execution on exactly the consumed unary token. -/
theorem parser_agreement (polarity clause : Bool) (a index seen all : Nat) :
    dispatch clause (LiteralDecision.result polarity a index seen) =
      fromParser (VerifierToken.run (AssignmentWord.payloadLength a) a
        ⟨if polarity then 3 else 4, 0, seen, if clause then 1 else 0, all, 1⟩
        (PrefixCode.encodeNat index)) := by
  rw [dispatch_eq, VerifierToken.unary]
  simp only [Nat.zero_add]
  split <;> rfl

theorem parsed (polarity clause : Bool) {a width index bound : Nat} (hw : a < 2 ^ width)
    (before source after : BitString) (hp : PrefixCode.parseNat source = some (index, after))
    (seen : Nat) (hwidth : width ≤ bound) (hseen : seen ≤ bound)
    (hformula : before.length + source.length ≤ bound) :
    ∃ t output, t ≤ 300 * (bound + 1) * (bound + 1) ∧
      steps (machine polarity clause) ⟨.running (machine polarity clause).start,
        LiteralParser.cursor a width before 0 (source.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen)⟩ t =
        ⟨.running (exitState (fromParser (VerifierToken.run (AssignmentWord.payloadLength a) a
          ⟨if polarity then 3 else 4, 0, seen, if clause then 1 else 0, 1, 1⟩
          (PrefixCode.encodeNat index)))), output⟩ ∧
      TapeEquiv output (LiteralParser.cursor a width (before ++ PrefixCode.encodeNat index) 0
        (after.map bitToSymbol ++ .mark :: SeenCounter.field 0
          (FirstOccurrenceParser.updated (AssignmentWord.payloadLength a) index seen))) := by
  have heq := PrefixCode.parseNat_reconstruct source index after hp
  have hlen := congrArg List.length heq
  simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
  obtain ⟨t, output, ht, hr, he⟩ := bounded_run polarity clause hw before after index seen hwidth hseen (by omega)
  refine ⟨t, output, ht, ?_, he⟩
  rw [parser_agreement polarity clause a index seen 1] at hr
  rw [← heq]
  simpa only [PrefixCode.encodeNat, List.map_append, List.map_replicate, List.map_cons,
    List.map_nil, bitToSymbol, List.append_assoc, List.cons_append, List.nil_append] using hr

end PNP.Intuitionistic.SATArithmetic.LiteralClause
