import PNP.Intuitionistic.LiteralParser
import PNP.TM.FirstOccurrence
import PNP.TM.SeenStorage

/-! Connect actual token preparation and first-occurrence bookkeeping to
the frozen parser guard. Assignment range is checked before seen changes.
The output stays at the lookup anchor with the token's zero pinned, ready
for the truth test or the parser's abort cleanup. -/
namespace PNP.Intuitionistic.SATArithmetic.FirstOccurrenceParser

open PNP.TM PNP.TM.Tape PNP.Strings

def updated (length index seen : Nat) : Nat :=
  if index ≤ seen ∧ index < length then nextSeen index seen else seen

theorem updated_bounds (length index seen : Nat) :
    seen ≤ updated length index seen ∧ updated length index seen ≤ seen + 1 := by
  unfold updated
  split
  · unfold nextSeen; split <;> omega
  · omega

theorem updated_le_length {length seen : Nat} (hseen : seen ≤ length) (index : Nat) :
    updated length index seen ≤ length := by
  unfold updated
  split
  · rename_i h
    unfold nextSeen
    split <;> omega
  · exact hseen

def guard : TM 140 := seq LiteralToken.rangeGuard FirstOccurrence.machine

def guardTime (length index seen width size : Nat) : Nat :=
  LiteralOffset.time length index + LiteralWorkspaceReset.time length index +
    FirstOccurrence.time length index seen width size

theorem guard_run (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (length index seen : Nat) (older : List Symbol) :
    ∃ t, t ≤ guardTime length index seen assignment.length formula.length ∧
      steps guard ⟨.running guard.start, FirstOccurrenceLoop.layout assignment formula length 0 index 0 seen older⟩ t =
        ⟨.halted (if index ≤ seen ∧ index < length then .accept else .reject),
          FirstOccurrenceLoop.layout assignment formula length 0 index 0 (updated length index seen) older⟩ := by
  obtain ⟨i, hi, hr⟩ := LiteralToken.range_run length index older (SeenCounter.data assignment formula 0 seen)
  have hr' : steps LiteralToken.rangeGuard ⟨.running LiteralToken.rangeGuard.start,
      FirstOccurrenceLoop.layout assignment formula length 0 index 0 seen older⟩ i =
      ⟨.halted (if index < length then .accept else .reject),
        FirstOccurrenceLoop.layout assignment formula length 0 index 0 seen older⟩ := by
    simpa only [FirstOccurrenceLoop.layout_offset] using hr
  by_cases hj : index < length
  · simp only [hj, ↓reduceIte] at hr'
    obtain ⟨j, hj', hs⟩ := FirstOccurrence.run assignment formula hf length index seen older
    obtain ⟨t, ht, he⟩ := seq_bounded_runs LiteralToken.rangeGuard FirstOccurrence.machine _ _ _ i j _ hr' hs
    refine ⟨t, by unfold guardTime; omega, ?_⟩
    by_cases hjs : index ≤ seen
    · simpa only [updated, hj, hjs, and_self, ↓reduceIte, FirstOccurrence.next, nextSeen] using he
    · have hne : index ≠ seen := by omega
      simpa only [updated, hj, hjs, false_and, ↓reduceIte, FirstOccurrence.next, hne] using he
  · simp only [hj, ↓reduceIte] at hr'
    obtain ⟨t, ht, he⟩ := seq_bounded_reject LiteralToken.rangeGuard FirstOccurrence.machine _ _ i hr'
    exact ⟨t, by unfold guardTime; omega, by simpa only [updated, hj, and_false, ↓reduceIte] using he⟩

def pinnedFormula (before after : BitString) : List Symbol :=
  before.map bitToSymbol ++ .blank :: after.map bitToSymbol

theorem pinned_no_mark (before after : BitString) : ∀ s ∈ pinnedFormula before after, s ≠ .mark := by
  intro s hs
  simp only [pinnedFormula, List.mem_append, List.mem_cons] at hs
  rcases hs with hs | rfl | hs
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> decide
  · decide
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> decide

def machine : TM 157 := seq LiteralToken.prepare guard
def time (length index seen width before after : Nat) : Nat :=
  LiteralIndex.time before width length 0 index + before + index + width + 3 +
    guardTime length index seen width (before + index + 1 + after)

theorem run (a width : Nat) (before after : BitString) (index seen : Nat) :
    ∃ t, t ≤ time (AssignmentWord.payloadLength a) index seen width before.length after.length ∧
      steps machine ⟨.running machine.start, LiteralParser.cursor a width before 0
        (List.replicate index .one ++ .zero :: (after.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen))⟩ t =
        ⟨.halted (if index ≤ seen ∧ index < AssignmentWord.payloadLength a then .accept else .reject),
          FirstOccurrenceLoop.layout (BinaryCounter.bits a width)
            (pinnedFormula (before ++ List.replicate index true) after) (AssignmentWord.payloadLength a) 0 index 0
            (updated (AssignmentWord.payloadLength a) index seen) []⟩ := by
  obtain ⟨i, hi, hr⟩ := LiteralToken.prepare_run (BinaryCounter.bits a width) before
    (AssignmentWord.payloadLength a) index (after.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen)
  have hp : LiteralToken.pinned (BinaryCounter.bits a width) (before ++ List.replicate index true)
      (AssignmentWord.payloadLength a) index (after.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen) =
      FirstOccurrenceLoop.layout (BinaryCounter.bits a width) (pinnedFormula (before ++ List.replicate index true) after)
        (AssignmentWord.payloadLength a) 0 index 0 seen [] := by
    rw [FirstOccurrenceLoop.layout_offset]
    simp only [LiteralToken.pinned, SeenCounter.data, pinnedFormula, List.append_assoc, List.cons_append]
  rw [hp] at hr
  obtain ⟨j, hj, hs⟩ := guard_run (BinaryCounter.bits a width)
    (pinnedFormula (before ++ List.replicate index true) after) (pinned_no_mark _ _)
    (AssignmentWord.payloadLength a) index seen []
  obtain ⟨t, ht, he⟩ := seq_bounded_runs LiteralToken.prepare guard _ _ _ i j _ hr hs
  refine ⟨t, ?_, he⟩
  simp only [BinaryCounter.bits_length, pinnedFormula, List.length_append, List.length_map,
    List.length_replicate, List.length_cons] at hi hj
  have hlen : before.length + index + (after.length + 1) = before.length + index + 1 + after.length := by omega
  rw [hlen] at hj
  unfold time
  omega

theorem time_bound {length index seen width before after bound : Nat}
    (hm : length ≤ bound) (hs : seen ≤ bound) (hw : width ≤ bound)
    (hf : before + index + 1 + after ≤ bound) :
    time length index seen width before after ≤ 200 * (bound + 1) * (bound + 1) := by
  have hj : index ≤ bound := by omega
  have hi := Nat.mul_le_mul hj
    (show 2 * (before + width + length + 0) + 2 * index + 13 ≤ 8 * bound + 13 by omega)
  have hr := LiteralLookup.time_bound hm hj
  have ho := FirstOccurrence.time_bound hm hj hs hw hf
  unfold time guardTime LiteralIndex.time
  unfold LiteralLookup.time at hr
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm bound] at hi hr ho ⊢
  omega

theorem bounded_run {a width bound : Nat} (hw : a < 2 ^ width) (before after : BitString) (index seen : Nat)
    (hwidth : width ≤ bound) (hseen : seen ≤ bound) (hformula : before.length + index + 1 + after.length ≤ bound) :
    ∃ t, t ≤ 200 * (bound + 1) * (bound + 1) ∧
      steps machine ⟨.running machine.start, LiteralParser.cursor a width before 0
        (List.replicate index .one ++ .zero :: (after.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen))⟩ t =
        ⟨.halted (if index ≤ seen ∧ index < AssignmentWord.payloadLength a then .accept else .reject),
          FirstOccurrenceLoop.layout (BinaryCounter.bits a width)
            (pinnedFormula (before ++ List.replicate index true) after) (AssignmentWord.payloadLength a) 0 index 0
            (updated (AssignmentWord.payloadLength a) index seen) []⟩ := by
  have hl := bitLength_le_of_lt_pow hw
  obtain ⟨t, ht, hr⟩ := run a width before after index seen
  exact ⟨t, Nat.le_trans ht (time_bound (by unfold AssignmentWord.payloadLength; omega) hseen hwidth hformula), hr⟩

def setupMachine : TM 41 := seq LiteralSetup.machine (SeenStorage.machine false)

theorem setup {a width : Nat} (ha : 1 ≤ a) (hw : a < 2 ^ width) (formula : BitString) :
    ∃ t, t ≤ 2 * width * width + 16 * width + 2 * formula.length + 26 ∧
      steps setupMachine ⟨.running setupMachine.start,
        BinaryCounter.layout (BinaryCounter.bits a width) [] (formula.map bitToSymbol ++ [.mark])⟩ t =
        ⟨.halted .accept, FirstOccurrenceLoop.layout (BinaryCounter.bits a width) (formula.map bitToSymbol)
          (AssignmentWord.payloadLength a) 0 0 0 0 []⟩ := by
  obtain ⟨i, hi, hr⟩ := LiteralParser.setup ha hw (formula.map bitToSymbol ++ [.mark])
  have hf : ∀ s ∈ formula.map bitToSymbol, s ≠ .mark := by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> decide
  have hs := SeenStorage.seed (BinaryCounter.bits a width) (formula.map bitToSymbol) hf
    (LiteralSetup.frame (AssignmentWord.payloadLength a) 0)
  have hp : AssignmentLookup.inputTape a width 0 [] (.mark :: (formula.map bitToSymbol ++ [.mark])) =
      SegmentScan.fromRight (LiteralSetup.frame (AssignmentWord.payloadLength a) 0)
        (.mark :: SeenStorage.body (BinaryCounter.bits a width) (formula.map bitToSymbol) []) := by
    rw [AssignmentLookup.inputTape, LiteralSetup.layout_eq]
    rfl
  rw [hp] at hr
  obtain ⟨t, ht, he⟩ := seq_bounded_runs LiteralSetup.machine (SeenStorage.machine false) _ _ _ i
    (2 * ((BinaryCounter.bits a width).length + (formula.map bitToSymbol).length) + 7) .accept hr hs
  refine ⟨t, ?_, ?_⟩
  · simp only [BinaryCounter.bits_length, List.length_map] at ht; omega
  · simpa only [FirstOccurrenceLoop.layout, FirstOccurrenceLoop.left, LiteralSetup.frame,
      OffsetCounter.requests, List.replicate_zero, List.nil_append] using he

theorem setup_zero (width : Nat) (formula : BitString) :
    ∃ t, t ≤ 2 * width + 3 ∧
      steps setupMachine ⟨.running setupMachine.start,
        BinaryCounter.layout (BinaryCounter.bits 0 width) [] (formula.map bitToSymbol ++ [.mark])⟩ t =
        ⟨.halted .reject, BinaryCounter.layout (BinaryCounter.bits 0 width) [] (formula.map bitToSymbol ++ [.mark])⟩ := by
  obtain ⟨i, hi, hr⟩ := LiteralSetup.zero width (formula.map bitToSymbol ++ [.mark])
  obtain ⟨t, ht, hs⟩ := seq_bounded_reject LiteralSetup.machine (SeenStorage.machine false) _ _ i hr
  exact ⟨t, by omega, by simpa only [BinaryCounter.bits_zero] using hs⟩

end PNP.Intuitionistic.SATArithmetic.FirstOccurrenceParser
