import PNP.Intuitionistic.ParserLoop

/-! One finite source machine performs assignment setup, complete parsing
and cleanup. Its decision is the frozen parser on the original formula
bits; the next bridge identifies that parser result with numeric `verify`. -/
namespace PNP.Intuitionistic.SATArithmetic.CheckerMachine

open PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.Strings

def enter : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, s, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 1, .mark => ⟨.halted .accept, s, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem enter_run (a width seen : Nat) (formula : BitString) :
    steps enter ⟨.running enter.start, FirstOccurrenceLoop.layout (BinaryCounter.bits a width)
      (formula.map bitToSymbol) (AssignmentWord.payloadLength a) 0 0 0 seen []⟩ (width + 2) =
      ⟨.halted .accept, ParserController.cursor a width [] formula 0 seen⟩ := by
  let F := LiteralSetup.frame (AssignmentWord.payloadLength a) 0
  let rest := formula.map bitToSymbol ++ .mark :: SeenCounter.field 0 seen
  have h0 := step_right enter 0 .mark .mark (.running 1) F
    ((BinaryCounter.bits a width).map bitToSymbol ++ .mark :: rest) rfl
  change steps enter ⟨.running 0, fromRight F
    (.mark :: ((BinaryCounter.bits a width).map bitToSymbol ++ .mark :: rest))⟩ 1 = _ at h0
  have h1 := scan_right enter 1 id ((BinaryCounter.bits a width).map bitToSymbol) (.mark :: F) (.mark :: rest) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.length_map, BinaryCounter.bits_length, List.map_id] at h1
  have h2 := step_right enter 1 .mark .mark (.halted .accept)
    (((BinaryCounter.bits a width).map bitToSymbol).reverse ++ .mark :: F) rest rfl
  have h : steps enter ⟨.running 0, fromRight F
      (.mark :: ((BinaryCounter.bits a width).map bitToSymbol ++ .mark :: rest))⟩ (1 + width + 1) =
      ⟨.halted .accept, fromRight (.mark :: (((BinaryCounter.bits a width).map bitToSymbol).reverse ++ .mark :: F)) rest⟩ := by
    rw [steps_add, steps_add, h0, h1]
    exact h2
  rw [show 1 + width + 1 = width + 2 by omega] at h
  simpa only [FirstOccurrenceLoop.layout, FirstOccurrenceLoop.left, SeenCounter.layout, SeenCounter.data,
    OffsetCounter.requests, F, rest, LiteralSetup.frame, List.replicate_zero, List.nil_append,
    ParserController.cursor, LiteralParser.cursor, LiteralIndex.cursor, List.map_nil, List.reverse_nil] using h

def parser : TM 3528 := WithCleanup.machine ParserController.machine ParserCleanup.machine

theorem parser_run {a width bound : Nat} (hw : a < 2 ^ width) (hwidth : width ≤ bound)
    (formula : BitString) (hformula : formula.length ≤ bound) :
    ∃ t output, t ≤ 500 * (bound + 1) * (bound + 1) * (bound + 1) ∧
      steps parser ⟨.running parser.start, ParserController.cursor a width [] formula 0 0⟩ t =
        ⟨.halted (if ParserSemantics.accepts (AssignmentWord.payloadLength a) a 0 false true false formula
          then .accept else .reject), output⟩ ∧
      TapeEquiv output (BinaryCounter.layout (BinaryCounter.bits a width) [] (formula.map bitToSymbol ++ [.mark])) := by
  obtain ⟨i, middle, hi, hr, he⟩ := ParserController.run hw hwidth [] formula 0 false true false (by omega) (by simpa)
  obtain ⟨before, rest, index, seen, hwhole, hj, hs, htape⟩ := he
  simp only [List.nil_append] at hwhole
  have hl := bitLength_le_of_lt_pow hw
  have hm : AssignmentWord.payloadLength a ≤ bound := by unfold AssignmentWord.payloadLength; omega
  obtain ⟨j, output, hb, hc, heq⟩ := ParserCleanup.run (BinaryCounter.bits a width) before rest
    (AssignmentWord.payloadLength a) index seen
  obtain ⟨actual, ha, he'⟩ := ExhaustiveSearch.run_equiv ParserCleanup.machine htape hc
  obtain ⟨t, ht, hr'⟩ := WithCleanup.run ParserController.machine ParserCleanup.machine _ _ _ i j _ hr ha
  refine ⟨t, actual, ?_, hr', ?_⟩
  · have hlen := congrArg List.length hwhole
    simp only [List.length_append] at hlen
    simp only [BinaryCounter.bits_length] at hb
    have hi' := Nat.mul_le_mul_right (ParserController.unit bound) (show formula.length + 1 ≤ bound + 1 by omega)
    change ParserController.budget formula.length bound ≤ (bound + 1) * ParserController.unit bound at hi'
    have ht' : t ≤ (bound + 1) * ParserController.unit bound + 14 * bound + 26 := by omega
    unfold ParserController.unit at ht'
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm bound] at ht' ⊢
    omega
  · rw [← hwhole] at heq
    exact he'.trans heq

def body : TM 3530 := seq enter parser
def machine : TM 3571 := seq FirstOccurrenceParser.setupMachine body

theorem positive {a width bound : Nat} (ha : 1 ≤ a) (hw : a < 2 ^ width) (hwidth : width ≤ bound)
    (formula : BitString) (hformula : formula.length ≤ bound) :
    ∃ t output, t ≤ 1000 * (bound + 1) * (bound + 1) * (bound + 1) ∧
      steps machine ⟨.running machine.start,
        BinaryCounter.layout (BinaryCounter.bits a width) [] (formula.map bitToSymbol ++ [.mark])⟩ t =
        ⟨.halted (if ParserSemantics.accepts (AssignmentWord.payloadLength a) a 0 false true false formula
          then .accept else .reject), output⟩ ∧
      TapeEquiv output (BinaryCounter.layout (BinaryCounter.bits a width) [] (formula.map bitToSymbol ++ [.mark])) := by
  obtain ⟨i, hi, hs⟩ := FirstOccurrenceParser.setup ha hw formula
  obtain ⟨j, output, hj, hp, he⟩ := parser_run hw hwidth formula hformula
  obtain ⟨k, hk, hb⟩ := seq_bounded_runs enter parser _ _ _ (width + 2) j _ (enter_run a width 0 formula) hp
  obtain ⟨t, ht, hr⟩ := seq_bounded_runs FirstOccurrenceParser.setupMachine body _ _ _ i k _ hs hb
  refine ⟨t, output, ?_, hr, he⟩
  have hsq := Nat.mul_le_mul hwidth hwidth
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hi hj ⊢
  omega

theorem zero (width : Nat) (formula : BitString) :
    ∃ t, t ≤ 2 * width + 3 ∧
      steps machine ⟨.running machine.start,
        BinaryCounter.layout (BinaryCounter.bits 0 width) [] (formula.map bitToSymbol ++ [.mark])⟩ t =
        ⟨.halted .reject, BinaryCounter.layout (BinaryCounter.bits 0 width) [] (formula.map bitToSymbol ++ [.mark])⟩ := by
  obtain ⟨i, hi, hr⟩ := FirstOccurrenceParser.setup_zero width formula
  obtain ⟨t, ht, hs⟩ := seq_bounded_reject FirstOccurrenceParser.setupMachine body _ _ i hr
  exact ⟨t, by omega, hs⟩

end PNP.Intuitionistic.SATArithmetic.CheckerMachine
