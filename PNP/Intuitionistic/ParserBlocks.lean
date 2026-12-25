import PNP.Intuitionistic.ParserSteps

/-! Complete literal-block calls in the finite parser controller, including
tag consumption, literal return dispatch and both malformed-input paths. -/
namespace PNP.Intuitionistic.SATArithmetic.ParserController

open PNP.TM PNP.TM.Tape PNP.Strings

def unit (bound : Nat) : Nat := 400 * (bound + 1) * (bound + 1)
def budget (length bound : Nat) : Nat := (length + 1) * unit bound

theorem unit_lower (bound : Nat) : 400 ≤ unit bound := by
  unfold unit
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
  omega

theorem budget_step {small large bound : Nat} (h : small < large) :
    unit bound + budget small bound ≤ budget large bound := by
  have hb := Nat.mul_le_mul_right (unit bound) (show small + 2 ≤ large + 1 by omega)
  rw [show small + 2 = (small + 1) + 1 by omega, Nat.add_mul, Nat.one_mul] at hb
  unfold budget
  omega

theorem unit_le_budget (length bound : Nat) : unit bound ≤ budget length bound := by
  unfold budget
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem literal_result (polarity clause : Bool) (a index seen : Nat) :
    LiteralClause.dispatch clause (LiteralDecision.result polarity a index seen) =
      if index ≤ seen ∧ index < AssignmentWord.payloadLength a then
        .clause (ParserSemantics.nextClauseFlag polarity clause (AssignmentWord.payloadLength a) a index)
      else .malformed := by
  unfold LiteralDecision.result
  split <;> rfl

theorem tag_length (polarity : Bool) : (VerifierToken.tag polarity).length = 2 := by cases polarity <;> rfl

theorem literal_block (polarity clause all openClause : Bool) {a width bound : Nat} (hw : a < 2 ^ width)
    (before source rest : BitString) (index seen : Nat) (hp : PrefixCode.parseNat source = some (index, rest))
    (hwidth : width ≤ bound) (hseen : seen ≤ bound) (hformula : before.length + 2 + source.length ≤ bound) :
    ∃ t output, t ≤ unit bound ∧
      steps machine ⟨.running (controlState 0 clause all openClause),
        cursor a width before (VerifierToken.tag polarity ++ source) 0 seen⟩ t =
          ⟨literalReturn all (LiteralClause.dispatch clause (LiteralDecision.result polarity a index seen)), output⟩ ∧
      TapeEquiv output (cursor a width (before ++ VerifierToken.tag polarity ++ PrefixCode.encodeNat index) rest 0
        (FirstOccurrenceParser.updated (AssignmentWord.payloadLength a) index seen)) := by
  have heq := PrefixCode.parseNat_reconstruct source index rest hp
  have hlen := congrArg List.length heq
  simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
  have hbefore : (before ++ VerifierToken.tag polarity).length + index + 1 + rest.length ≤ bound := by
    simp only [List.length_append, tag_length]; omega
  obtain ⟨t, output, ht, hr, he⟩ := LiteralClause.bounded_run polarity clause hw
    (before ++ VerifierToken.tag polarity) rest index seen hwidth hseen hbefore
  have hr' : steps (LiteralClause.machine polarity clause) ⟨.running (LiteralClause.machine polarity clause).start,
      cursor a width (before ++ VerifierToken.tag polarity) source 0 seen⟩ t =
      ⟨.running (LiteralClause.exitState (LiteralClause.dispatch clause (LiteralDecision.result polarity a index seen))), output⟩ := by
    rw [← heq]
    simpa only [cursor, PrefixCode.encodeNat, List.map_append, List.map_replicate, List.map_cons,
      List.map_nil, bitToSymbol, List.append_assoc, List.cons_append, List.nil_append] using hr
  have hcall := literal_run polarity clause all _ _ t _ hr'
  have htag := literal_tag polarity clause all openClause a width before source seen
  refine ⟨2 + (t + 1), output, ?_, ?_, he⟩
  · unfold unit
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at ht ⊢
    omega
  · rw [steps_add, htag]
    exact hcall

theorem missing_block (polarity clause all openClause : Bool) {a width bound : Nat} (hw : a < 2 ^ width)
    (before source : BitString) (seen : Nat) (hp : PrefixCode.parseNat source = none)
    (hwidth : width ≤ bound) (hformula : before.length + 2 + source.length ≤ bound) :
    ∃ t, t ≤ unit bound ∧
      steps machine ⟨.running (controlState 0 clause all openClause),
        cursor a width before (VerifierToken.tag polarity ++ source) 0 seen⟩ t =
          ⟨.halted .reject, cursor a width (before ++ VerifierToken.tag polarity ++ source) [] source.length seen⟩ := by
  obtain ⟨t, ht, hr⟩ := LiteralClause.unterminated polarity clause a width (before ++ VerifierToken.tag polarity) source hp seen
  have hcall := literal_run polarity clause all _ _ t .unterminated hr
  have htag := literal_tag polarity clause all openClause a width before source seen
  refine ⟨2 + (t + 1), ?_, ?_⟩
  · have hl := bitLength_le_of_lt_pow hw
    have hm : AssignmentWord.payloadLength a ≤ bound := by unfold AssignmentWord.payloadLength; omega
    simp only [List.length_append, tag_length] at ht
    have hprod := Nat.mul_le_mul (show source.length ≤ bound by omega)
      (show 2 * (before.length + 2 + width + AssignmentWord.payloadLength a + 0) + 2 * source.length + 13 ≤ 8 * bound + 13 by omega)
    unfold LiteralIndex.time at ht
    unfold unit
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm bound] at hprod ht ⊢
    omega
  · rw [steps_add, htag]
    exact hcall

end PNP.Intuitionistic.SATArithmetic.ParserController
