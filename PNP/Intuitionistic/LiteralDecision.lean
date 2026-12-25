import PNP.Intuitionistic.FirstOccurrenceParser
import PNP.TM.GuardedChoice

/-! The prepared literal's validity and truth are separate finite-control
results. Every completed-token result restores its zero, clears j, and
returns after the token while preserving the assignment and updated seen.
The machine receives neither j nor the truth value as a compiled parameter. -/
namespace PNP.Intuitionistic.SATArithmetic.LiteralDecision

open PNP.TM PNP.TM.Tape PNP.Strings

def machine (polarity : Bool) : TM 410 :=
  GuardedChoice.machine FirstOccurrenceParser.guard (LiteralLookup.machine polarity) LiteralToken.cleanup

def result (polarity : Bool) (a index seen : Nat) : GuardedChoice.Result :=
  if index ≤ seen ∧ index < AssignmentWord.payloadLength a then
    .value (decide (LiteralTrue (if polarity then 3 else 4) a (AssignmentWord.payloadLength a) index))
  else .invalid

def prepared (a width : Nat) (before after : BitString) (index seen : Nat) : Tape :=
  FirstOccurrenceLoop.layout (BinaryCounter.bits a width) (FirstOccurrenceParser.pinnedFormula before after)
    (AssignmentWord.payloadLength a) 0 index 0 seen []

theorem prepared_eq (a width : Nat) (before after : BitString) (index seen : Nat) :
    prepared a width before after index seen =
      LiteralToken.pinned (BinaryCounter.bits a width) before (AssignmentWord.payloadLength a) index
        (after.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen) := by
  rw [prepared, FirstOccurrenceLoop.layout_offset]
  simp only [LiteralToken.pinned, SeenCounter.data, FirstOccurrenceParser.pinnedFormula,
    List.append_assoc, List.cons_append]

theorem prepared_lookup (a width : Nat) (before after : BitString) (index seen : Nat) :
    prepared a width before after index seen =
      AssignmentLookup.inputTape a width index []
        (.mark :: (FirstOccurrenceParser.pinnedFormula before after ++ .mark :: SeenCounter.field 0 seen)) := by
  rw [prepared, FirstOccurrenceLoop.layout_offset]
  rfl

def time (length index seen width before after : Nat) : Nat :=
  FirstOccurrenceParser.guardTime length index seen width (before + 1 + after) +
    LiteralLookup.time length index + 2 * length + 2 * index + 9 + (width + before + 3)

theorem run (polarity : Bool) {a width : Nat} (hw : a < 2 ^ width)
    (before after : BitString) (index seen : Nat) :
    ∃ t output, t ≤ time (AssignmentWord.payloadLength a) index seen width before.length after.length ∧
      steps (machine polarity) ⟨.running (machine polarity).start, prepared a width before after index seen⟩ t =
        ⟨.running (GuardedChoice.exitState (n := 140) (m := 231) (k := 12) (result polarity a index seen)), output⟩ ∧
      TapeEquiv output (LiteralParser.cursor a width (before ++ [false]) 0
        (after.map bitToSymbol ++ .mark :: SeenCounter.field 0
          (FirstOccurrenceParser.updated (AssignmentWord.payloadLength a) index seen))) := by
  obtain ⟨i, hi, hg⟩ := FirstOccurrenceParser.guard_run (BinaryCounter.bits a width)
    (FirstOccurrenceParser.pinnedFormula before after) (FirstOccurrenceParser.pinned_no_mark _ _)
    (AssignmentWord.payloadLength a) index seen []
  change steps FirstOccurrenceParser.guard ⟨.running FirstOccurrenceParser.guard.start,
    prepared a width before after index seen⟩ i =
      ⟨.halted (if index ≤ seen ∧ index < AssignmentWord.payloadLength a then .accept else .reject),
        prepared a width before after index (FirstOccurrenceParser.updated (AssignmentWord.payloadLength a) index seen)⟩ at hg
  obtain ⟨j, output, hj, hc, he⟩ := LiteralToken.cleanup_run (BinaryCounter.bits a width) before
    (AssignmentWord.payloadLength a) index (after.map bitToSymbol ++ .mark :: SeenCounter.field 0
      (FirstOccurrenceParser.updated (AssignmentWord.payloadLength a) index seen))
  rw [← prepared_eq] at hc
  simp only [BinaryCounter.bits_length, FirstOccurrenceParser.pinnedFormula, List.length_append,
    List.length_map, List.length_cons] at hi hj
  rw [show before.length + (after.length + 1) = before.length + 1 + after.length by omega] at hi
  by_cases hv : index ≤ seen ∧ index < AssignmentWord.payloadLength a
  · simp only [hv] at hg
    obtain ⟨k, hk, ht⟩ := AssignmentLookup.run polarity hw index []
      (.mark :: (FirstOccurrenceParser.pinnedFormula before after ++ .mark :: SeenCounter.field 0
        (FirstOccurrenceParser.updated (AssignmentWord.payloadLength a) index seen)))
    rw [← prepared_lookup] at ht
    simp only [hv.2, true_and] at ht
    obtain ⟨t, hb, hr⟩ := GuardedChoice.valid FirstOccurrenceParser.guard (LiteralLookup.machine polarity)
      LiteralToken.cleanup _ _ _ _ i k j _ hg ht hc
    refine ⟨t, output, by unfold time; omega, ?_, he⟩
    by_cases hp : LiteralTrue (if polarity then 3 else 4) a (AssignmentWord.payloadLength a) index
    · simpa only [result, hv, hp, ↓reduceIte, decide_true, GuardedChoice.truth] using hr
    · simpa only [result, hv, hp, ↓reduceIte, decide_false, GuardedChoice.truth] using hr
  · simp only [hv, ↓reduceIte] at hg
    obtain ⟨t, hb, hr⟩ := GuardedChoice.invalid FirstOccurrenceParser.guard (LiteralLookup.machine polarity)
      LiteralToken.cleanup _ _ _ i j hg hc
    exact ⟨t, output, by unfold time; omega, by simpa only [result, hv, ↓reduceIte] using hr, he⟩

/-- The caller stores the old clause bit in finite control. A valid false
literal leaves it unchanged; a true literal sets it. Invalid input has no
clause successor even when the old clause was already satisfied. -/
def clauseResult (clause : Bool) : GuardedChoice.Result → Option Bool
  | .invalid => none
  | .value truth => some (clause || truth)

theorem clauseResult_eq (polarity clause : Bool) (a index seen : Nat) :
    clauseResult clause (result polarity a index seen) =
      if index ≤ seen ∧ index < AssignmentWord.payloadLength a then
        some (decide (nextClause (if polarity then 3 else 4) a (AssignmentWord.payloadLength a) index
          (if clause then 1 else 0) = 1))
      else none := by
  unfold result
  split
  · simp only [clauseResult, nextClause]
    cases clause <;> split <;> simp_all
  · rfl

end PNP.Intuitionistic.SATArithmetic.LiteralDecision
