import PNP.Complexity.TransitionRow
import PNP.TM.FrameRoutes

/-! Navigation from an actual row boundary to an outer counter location and
back to the same suffix. The generated-frame invariant is separate from the
arbitrary protected workspace beyond the outer delimiter. -/

namespace PNP.Complexity.TransitionRowNavigation

open PNP.Strings PNP.TM PNP.TM.Encoding UniversalBoundedNP
open SegmentScan TripleMark FrameRoutes

theorem nextFrame_eq (n gap : Nat) (values : List (Transition n)) (older : List Symbol) :
    FixedTransitionLists.nextFrame n gap values older =
      frame (12 * (n + 2)) gap values.length ++ older := by
  simp [FixedTransitionLists.nextFrame, GapCounterPrepare.copyFrame, GapCounterPrepare.pair,
    SparseWord.symbol, bitToSymbol, frame, List.reverse_append, List.reverse_cons, List.append_assoc]

theorem betweenFrame_eq (n : Nat) (values : List (Transition n)) (older : List Symbol) :
    TransitionListPair.betweenFrame n values older =
      frame (12 * (n + 2)) 0 values.length ++ older := by
  simp [TransitionListPair.betweenFrame, CounterPrepare.copyFrame, CounterPrepare.pair,
    bitToSymbol, frame, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- The newly retained prefix is independent of the protected older tape. -/
def rowPrefix (n : Nat) (row : Row n) : List Symbol :=
  frame (12 * (n + 2)) (TransitionListPair.gapSize n row.2.2.1) row.2.2.2.length ++
  frame (12 * (n + 2)) (TransitionListPair.gapSize n row.2.1) row.2.2.1.length ++
  frame (12 * (n + 2)) (TransitionListPair.gapSize n row.1) row.2.1.length ++
  frame (12 * (n + 2)) 0 row.1.length

theorem finalFrame_eq (n : Nat) (row : Row n) (older : List Symbol) :
    TransitionRow.finalFrame n row older = rowPrefix n row ++ older := by
  simp only [TransitionRow.finalFrame, nextFrame_eq, betweenFrame_eq, rowPrefix, List.append_assoc]

theorem rowPrefix_safe (n : Nat) (row : Row n) : Safe (rowPrefix n row) :=
  ((frame_safe _ _ _).append (frame_safe _ _ _)).append
    (frame_safe _ _ _) |>.append (frame_safe _ _ _)

/-- Arbitrarily many further lists preserve the invariant, despite the
input-dependent gaps and item counts. -/
def listPrefix (n gap : Nat) : List (List (Transition n)) → List Symbol
  | [] => []
  | values :: rest => listPrefix n (TransitionListPair.gapSize n values) rest ++
      frame (12 * (n + 2)) gap values.length

def lastGap (n gap : Nat) : List (List (Transition n)) → Nat
  | [] => gap
  | values :: rest => lastGap n (TransitionListPair.gapSize n values) rest

theorem listPrefix_safe (n gap : Nat) (lists : List (List (Transition n))) :
    Safe (listPrefix n gap lists) := by
  induction lists generalizing gap with
  | nil => exact safe_nil
  | cons values rest ih => exact (ih _).append (frame_safe _ _ _)

theorem parsedTape_eq (n gap : Nat) (lists : List (List (Transition n)))
    (suffix : BitString) (older : List Symbol) :
    FixedTransitionLists.parsedTape n gap lists suffix older =
      GapValidatedList.resumeTape (12 * (n + 2)) (lastGap n gap lists) suffix
        (listPrefix n gap lists ++ older) := by
  induction lists generalizing gap older with
  | nil => rfl
  | cons values rest ih =>
      simpa only [FixedTransitionLists.parsedTape, listPrefix, lastGap, nextFrame_eq,
        List.append_assoc] using ih (TransitionListPair.gapSize n values)
          (FixedTransitionLists.nextFrame n gap values older)

def protectedFrame (word outer : List Symbol) : List Symbol :=
  word ++ [.one] ++ delimiter ++ outer

def returnTail (bound gap : Nat) (input : BitString) : List Symbol :=
  List.replicate (bound - 5) .one ++ List.replicate gap .blank ++
    .mark :: (input.map bitToSymbol ++ [.blank])

theorem bound_layout (bound gap : Nat) (input : BitString) (word outer : List Symbol)
    (hb : 5 ≤ bound) :
    GapCounterPrepare.inputTape bound gap input (protectedFrame word outer) =
      MarkedReturn.inputTape (.mark :: (word ++ [.one])) outer (returnTail bound gap input) := by
  have heq : bound = 5 + (bound - 5) := by omega
  simp only [GapCounterPrepare.inputTape, BoundedUnary.layout, List.replicate_zero,
    List.nil_append, protectedFrame, MarkedReturn.inputTape, returnTail]
  have hrep : List.replicate bound Symbol.one = List.replicate 5 Symbol.one ++ List.replicate (bound - 5) Symbol.one := by
    rw [List.replicate_append_replicate, ← heq]
  rw [hrep]
  simp [List.replicate_succ, List.append_assoc]

/-- Return to the suffix after the three temporary marks have been restored. -/
def toSuffix : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .one | .blank => ⟨.running 0, s, .right⟩
    | .mark => ⟨.halted .accept, s, .right⟩
    | .zero => ⟨.halted .reject, s, .stay⟩

theorem toSuffix_exact (bound gap : Nat) (input : BitString) (older : List Symbol) :
    steps toSuffix ⟨.running toSuffix.start, GapCounterPrepare.inputTape bound gap input older⟩
      (bound + gap + 1) =
      ⟨.halted .accept, GapValidatedList.resumeTape bound gap input older⟩ := by
  let lead := List.replicate bound Symbol.one ++ List.replicate gap Symbol.blank
  let tail := input.map bitToSymbol ++ [Symbol.blank]
  have hs := SegmentScan.scan_right toSuffix 0 id lead (.mark :: older) (.mark :: tail) (by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs <;>
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> rfl)
  have he := step_right toSuffix 0 .mark .mark (.halted .accept)
    (lead.reverse ++ .mark :: older) tail rfl
  have ht : steps toSuffix
      ⟨.running 0, fromRight (.mark :: older) (lead ++ .mark :: tail)⟩
      (lead.length + 1) = ⟨.halted .accept, fromRight (.mark :: (lead.reverse ++ .mark :: older)) tail⟩ := by
    rw [steps_add, hs]
    simpa using he
  simpa [GapCounterPrepare.inputTape, BoundedUnary.layout, GapValidatedList.resumeTape,
    lead, tail, List.reverse_append, List.append_assoc] using ht

def visit : TM 13 := seq GapValidatedList.returnMachine MarkedReturn.visit
def returnMachine : TM 11 := seq MarkedReturn.returnMachine toSuffix
def machine : TM 24 := seq visit returnMachine

theorem visit_run (bound gap : Nat) (input : BitString) (word outer : List Symbol)
    (hb : 5 ≤ bound) (hword : Safe word) :
    ∃ k, k ≤ bound + gap + word.length + 16 ∧
      steps visit ⟨.running visit.start,
        GapValidatedList.resumeTape bound gap input (protectedFrame word outer)⟩ k =
        ⟨.halted .accept, MarkedReturn.outerTape (.mark :: (word ++ [.one])) outer (returnTail bound gap input)⟩ := by
  have hf := GapValidatedList.return_exact bound gap input (protectedFrame word outer)
  obtain ⟨j, hj, ht⟩ := MarkedReturn.visit_run (.mark :: (word ++ [.one])) outer
    (returnTail bound gap input) (outward hword)
  rw [← bound_layout bound gap input word outer hb] at ht
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs GapValidatedList.returnMachine MarkedReturn.visit _ _ _
    (bound + gap + 3) j .accept hf ht
  simp only [List.length_cons, List.length_append, List.length_nil] at hj
  exact ⟨k, by omega, hu⟩

theorem return_run (bound gap : Nat) (input : BitString) (word outer : List Symbol)
    (hb : 5 ≤ bound) (hword : Safe word) :
    ∃ k, k ≤ bound + gap + word.length + 14 ∧
      steps returnMachine ⟨.running returnMachine.start,
        MarkedReturn.outerTape (.mark :: (word ++ [.one])) outer (returnTail bound gap input)⟩ k =
        ⟨.halted .accept, GapValidatedList.resumeTape bound gap input (protectedFrame word outer)⟩ := by
  obtain ⟨j, hj, ht⟩ := MarkedReturn.return_run (.mark :: (word ++ [.one])) outer
    (returnTail bound gap input) (inward hword)
  rw [← bound_layout bound gap input word outer hb] at ht
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs MarkedReturn.returnMachine toSuffix _ _ _
    j (bound + gap + 1) .accept ht (toSuffix_exact bound gap input (protectedFrame word outer))
  simp only [List.length_cons, List.length_append, List.length_nil] at hj
  exact ⟨k, by omega, hu⟩

theorem round_trip (bound gap : Nat) (input : BitString) (word outer : List Symbol)
    (hb : 5 ≤ bound) (hword : Safe word) :
    ∃ k, k ≤ 2 * (bound + gap + word.length) + 30 ∧
      steps machine ⟨.running machine.start,
        GapValidatedList.resumeTape bound gap input (protectedFrame word outer)⟩ k =
        ⟨.halted .accept, GapValidatedList.resumeTape bound gap input (protectedFrame word outer)⟩ := by
  obtain ⟨i, hi, ht⟩ := visit_run bound gap input word outer hb hword
  obtain ⟨j, hj, hu⟩ := return_run bound gap input word outer hb hword
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs visit returnMachine _ _ _ i j .accept ht hu
  exact ⟨k, by omega, hv⟩

theorem parsed_row_round_trip (n : Nat) (row : Row n) (suffix : BitString)
    (word outer : List Symbol) (hword : Safe word) :
    ∃ k, k ≤ 2 * (12 * (n + 2) + TransitionListPair.gapSize n row.2.2.2 +
        (rowPrefix n row ++ word).length) + 30 ∧
      steps machine ⟨.running machine.start,
        TransitionRow.parsedTape n row suffix (protectedFrame word outer)⟩ k =
        ⟨.halted .accept, TransitionRow.parsedTape n row suffix (protectedFrame word outer)⟩ := by
  have h := round_trip (12 * (n + 2)) (TransitionListPair.gapSize n row.2.2.2) suffix
    (rowPrefix n row ++ word) outer (by omega) ((rowPrefix_safe n row).append hword)
  simpa only [TransitionRow.parsedTape_resume, finalFrame_eq, protectedFrame, List.append_assoc] using h

theorem parsed_lists_round_trip (n gap : Nat) (lists : List (List (Transition n)))
    (suffix : BitString) (word outer : List Symbol) (hword : Safe word) :
    ∃ k, k ≤ 2 * (12 * (n + 2) + lastGap n gap lists +
        (listPrefix n gap lists ++ word).length) + 30 ∧
      steps machine ⟨.running machine.start,
        FixedTransitionLists.parsedTape n gap lists suffix (protectedFrame word outer)⟩ k =
        ⟨.halted .accept, FixedTransitionLists.parsedTape n gap lists suffix (protectedFrame word outer)⟩ := by
  have h := round_trip (12 * (n + 2)) (lastGap n gap lists) suffix
    (listPrefix n gap lists ++ word) outer (by omega) ((listPrefix_safe n gap lists).append hword)
  simpa only [parsedTape_eq, protectedFrame, List.append_assoc] using h

theorem parsed_row_round_trip_linear (n : Nat) (row : Row n) (suffix : BitString)
    (word outer : List Symbol) (hword : Safe word) :
    ∃ k, k ≤ 10 * (12 * (n + 2)) + 4 * ((rowCode n).encode row).length + 2 * word.length + 46 ∧
      steps machine ⟨.running machine.start,
        TransitionRow.parsedTape n row suffix (protectedFrame word outer)⟩ k =
        ⟨.halted .accept, TransitionRow.parsedTape n row suffix (protectedFrame word outer)⟩ := by
  obtain ⟨k, hk, ht⟩ := parsed_row_round_trip n row suffix word outer hword
  have hspan := TransitionRow.parsedTape_left_bound n row [] []
  rw [TransitionRow.parsedTape_resume, finalFrame_eq] at hspan
  simp only [GapValidatedList.resumeTape, List.map_nil, List.nil_append, fromRight,
    List.length_cons, List.length_append, List.length_replicate, List.length_nil,
    Nat.add_zero] at hspan
  simp only [List.length_append] at hk
  exact ⟨k, by omega, ht⟩

/-- The full suffix-to-counter-to-suffix trip can precede the next semantic
row call, including all of that call's malformed-input exits. -/
def nextMachine : TM 269 := seq machine TransitionRow.nextMachine

theorem next_run (n gap : Nat) (input : BitString) (word outer : List Symbol) (hword : Safe word) :
    ∃ k, k ≤ 2 * (12 * (n + 2) + gap + word.length) + 30 +
        41 * (12 * (n + 2) + gap + input.length + 5) * (12 * (n + 2) + gap + input.length + 5) ∧
      steps nextMachine ⟨.running nextMachine.start,
        GapValidatedList.resumeTape (12 * (n + 2)) gap input (protectedFrame word outer)⟩ k =
        ⟨.halted (if ((rowCode n).parse input).isSome then .accept else .reject),
          FixedTransitionLists.resultTape n 4 gap input (protectedFrame word outer)⟩ := by
  obtain ⟨i, hi, ht⟩ := round_trip (12 * (n + 2)) gap input word outer (by omega) hword
  obtain ⟨j, hj, hu⟩ := TransitionRow.next_run n gap input (protectedFrame word outer)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs machine TransitionRow.nextMachine _ _ _ i j
    (if ((rowCode n).parse input).isSome then .accept else .reject) ht hu
  exact ⟨k, by omega, hv⟩

end PNP.Complexity.TransitionRowNavigation
