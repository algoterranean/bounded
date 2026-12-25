import PNP.Intuitionistic.VerifierToken

/-! Boolean control flags for the existing arithmetic parser, with equations
for complete tags and literals. Acceptance is exactly a final ParserState;
this is a view of `VerifierToken.run`, not a second parser definition. -/
namespace PNP.Intuitionistic.SATArithmetic.ParserSemantics

open PNP.Strings

def frame (seen : Nat) (clause all openClause : Bool) : ParserState :=
  ⟨0, 0, seen, if clause then 1 else 0, if all then 1 else 0, if openClause then 1 else 0⟩
def success : Option ParserState → Bool
  | none => false
  | some s => decide (s = ParserState.final s.seen)
def accepts (m a seen : Nat) (clause all openClause : Bool) (source : BitString) : Bool :=
  success (VerifierToken.run m a (frame seen clause all openClause) source)

def nextClauseFlag (polarity clause : Bool) (m a index : Nat) : Bool :=
  clause || decide (LiteralTrue (if polarity then 3 else 4) a m index)

theorem nextClauseFlag_eq (polarity clause : Bool) (m a index : Nat) :
    (if nextClauseFlag polarity clause m a index then 1 else 0) =
      nextClause (if polarity then 3 else 4) a m index (if clause then 1 else 0) := by
  cases clause <;> by_cases h : LiteralTrue (if polarity then 3 else 4) a m index <;>
    simp [nextClauseFlag, nextClause, h]

theorem empty (m a seen : Nat) (clause all openClause : Bool) :
    accepts m a seen clause all openClause [] = false := by
  simp [accepts, VerifierToken.run, frame, success, ParserState.final]

theorem single (m a seen : Nat) (clause all openClause b : Bool) :
    accepts m a seen clause all openClause [b] = false := by
  cases b <;> simp [accepts, VerifierToken.run, frame, parserNext, success, ParserState.final]

theorem endClause (m a seen : Nat) (clause all openClause : Bool) (rest : BitString) :
    accepts m a seen clause all openClause (false :: false :: rest) =
      accepts m a seen false (all && clause) false rest := by
  have hr := VerifierToken.run_append m a (frame seen clause all openClause) [false, false] rest
  rw [show frame seen clause all openClause =
    ⟨0, 0, seen, if clause then 1 else 0, if all then 1 else 0, if openClause then 1 else 0⟩ by rfl,
    VerifierToken.endClause] at hr
  have hmul : (if all then 1 else 0) * (if clause then 1 else 0) = (if all && clause then 1 else 0) := by
    cases all <;> cases clause <;> rfl
  simpa only [accepts, List.cons_append, List.nil_append, Option.bind_some, hmul, frame] using congrArg success hr

theorem finish (m a seen : Nat) (clause all openClause : Bool) (rest : BitString) :
    accepts m a seen clause all openClause (true :: true :: rest) =
      ((!openClause) && all && !clause && rest.isEmpty) := by
  have hr := VerifierToken.run_append m a (frame seen clause all openClause) [true, true] rest
  change VerifierToken.run m a (frame seen clause all openClause) (true :: true :: rest) = _ at hr
  rw [frame, VerifierToken.finish] at hr
  unfold accepts frame
  rw [hr]
  cases openClause <;> cases clause <;> cases all <;> cases rest with
  | nil => simp [success, ParserState.final, VerifierToken.run]
  | cons b bs => simp [success, VerifierToken.afterFinish]

theorem literal (polarity : Bool) (m a index seen : Nat) (clause all openClause : Bool) (rest : BitString) :
    accepts m a seen clause all openClause (VerifierToken.tag polarity ++ PrefixCode.encodeNat index ++ rest) =
      if index ≤ seen ∧ index < m then
        accepts m a (nextSeen index seen) (nextClauseFlag polarity clause m a index) all true rest
      else false := by
  have hr := VerifierToken.run_append m a (frame seen clause all openClause)
    (VerifierToken.tag polarity ++ PrefixCode.encodeNat index) rest
  rw [frame, VerifierToken.literal] at hr
  unfold accepts frame
  rw [hr]
  by_cases hv : index ≤ seen ∧ index < m
  · simp only [hv, ↓reduceIte]
    rw [← nextClauseFlag_eq]
    rfl
  · simp [hv, success]

theorem unterminated (polarity : Bool) (m a seen : Nat) (clause all openClause : Bool) (source : BitString)
    (hp : PrefixCode.parseNat source = none) :
    accepts m a seen clause all openClause (VerifierToken.tag polarity ++ source) = false := by
  have he := (PrefixCode.parseNat_none_iff source).mp hp
  have hr := VerifierToken.ones polarity m a source.length 0 seen (if clause then 1 else 0) (if all then 1 else 0)
  have hh : VerifierToken.run m a (frame seen clause all openClause) (VerifierToken.tag polarity ++ source) =
      some ⟨if polarity then 3 else 4, source.length, seen, if clause then 1 else 0, if all then 1 else 0, 1⟩ := by
    rw [he]
    cases polarity with
    | false => simpa only [Nat.zero_add, List.length_replicate] using hr
    | true => simpa only [Nat.zero_add, List.length_replicate] using hr
  unfold accepts
  rw [hh]
  cases polarity <;> simp [success, ParserState.final]

end PNP.Intuitionistic.SATArithmetic.ParserSemantics
