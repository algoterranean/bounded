import PNP.Complexity.FixedTransitionLists

/-! Validate the canonical four-list row, in zero/one/blank/mark order.
The first entry starts at the constructed bound; the next-row entry starts
on a preceding row's unused suffix. Both include rejection by any list and
retain the exact recursively accumulated frames. -/

namespace PNP.Complexity.TransitionRow

open PNP.Strings PNP.TM PNP.TM.Encoding UniversalBoundedNP
open TransitionListPair (gapSize betweenFrame)

def tailLists (row : Row n) : List (List (Transition n)) := [row.2.1, row.2.2.1, row.2.2.2]
def lists (row : Row n) : List (List (Transition n)) := row.1 :: tailLists row

theorem encode_lists (n : Nat) (row : Row n) :
    PrefixCode.encodeItems (transitionCode n).list (lists row) = (rowCode n).encode row := by
  simp [lists, tailLists, PrefixCode.encodeItems, rowCode, PrefixCode.prod]

theorem parse_lists (n : Nat) (input suffix : BitString) (row : Row n)
    (hp : (rowCode n).parse input = some (row, suffix)) :
    PrefixCode.parseItems (transitionCode n).list 4 input = some (lists row, suffix) := by
  rw [← (rowCode n).reconstruct input row suffix hp, ← encode_lists]
  exact PrefixCode.parseItems_encodeItems (transitionCode n).list (lists row) suffix

def check (n : Nat) (input : BitString) : Bool :=
  match (transitionCode n).list.parse input with
  | none => false
  | some (_, suffix) => FixedTransitionLists.check n 3 suffix

theorem check_eq_parse (n : Nat) (input : BitString) :
    check n input = ((rowCode n).parse input).isSome := by
  cases h₁ : (transitionCode n).list.parse input with
  | none => simp [check, rowCode, PrefixCode.prod, h₁]
  | some p₁ =>
      obtain ⟨a, s₁⟩ := p₁
      cases h₂ : (transitionCode n).list.parse s₁ with
      | none => simp [check, FixedTransitionLists.check, rowCode, PrefixCode.prod, h₁, h₂]
      | some p₂ =>
          obtain ⟨b, s₂⟩ := p₂
          cases h₃ : (transitionCode n).list.parse s₂ with
          | none => simp [check, FixedTransitionLists.check, rowCode, PrefixCode.prod, h₁, h₂, h₃]
          | some p₃ =>
              obtain ⟨c, s₃⟩ := p₃
              cases h₄ : (transitionCode n).list.parse s₃ <;>
                simp [check, FixedTransitionLists.check, rowCode, PrefixCode.prod, h₁, h₂, h₃, h₄]

def machine : TM 242 := seq ValidatedList.machine (FixedTransitionLists.machine 3)

def resultTape (n : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  match (transitionCode n).list.parse input with
  | none => ValidatedList.resultTape (12 * (n + 2)) input leftFrame
  | some (values, suffix) => FixedTransitionLists.resultTape n 3 (gapSize n values) suffix (betweenFrame n values leftFrame)

theorem run (n : Nat) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 37 * (12 * (n + 2) + input.length + 5) * (12 * (n + 2) + input.length + 5) ∧
      steps machine ⟨.running machine.start, CounterPrepare.inputTape (12 * (n + 2)) input leftFrame⟩ k =
        ⟨.halted (if check n input then .accept else .reject), resultTape n input leftFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := ValidatedList.run (12 * (n + 2)) input leftFrame
  rw [ConstructedTransitionList.list_check_eq_parse] at ht
  cases hp : (transitionCode n).list.parse input with
  | none =>
      simp only [hp] at ht
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject ValidatedList.machine (FixedTransitionLists.machine 3) _ _ i ht
      refine ⟨k, Nat.le_trans (Nat.le_trans hk hi) ?_, by simpa only [check, resultTape, hp] using hu⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 37))
  | some parsed =>
      obtain ⟨values, suffix⟩ := parsed
      simp only [hp, Option.isSome_some, ↓reduceIte, TransitionListPair.first_exit n input suffix values leftFrame hp] at ht
      obtain ⟨j, hj, hu⟩ := FixedTransitionLists.run n 3 (gapSize n values) suffix (betweenFrame n values leftFrame)
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs ValidatedList.machine (FixedTransitionLists.machine 3) _ _ _ i j
        (if FixedTransitionLists.check n 3 suffix then .accept else .reject) ht hu
      have hspan := FixedTransitionLists.parsed_span n input suffix values hp
      have hm := Nat.mul_le_mul
        (show 31 * (12 * (n + 2) + gapSize n values + suffix.length + 5) ≤ 31 * (12 * (n + 2) + input.length + 5) by omega)
        (show 12 * (n + 2) + gapSize n values + suffix.length + 5 ≤ 12 * (n + 2) + input.length + 5 by omega)
      have hsum := Nat.add_le_add hi (Nat.le_trans hj hm)
      refine ⟨k, Nat.le_trans hk ?_, by simpa only [check, resultTape, hp] using hv⟩
      simp only [Nat.mul_assoc] at hsum ⊢
      omega

theorem result_keepsFrames (n : Nat) (input : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (resultTape n input leftFrame) := by
  cases hp : (transitionCode n).list.parse input with
  | none => simpa only [resultTape, hp] using ValidatedList.result_keepsFrames (12 * (n + 2)) input leftFrame
  | some parsed =>
      obtain ⟨values, suffix⟩ := parsed
      have h := FixedTransitionLists.result_keepsFrames n 3 (gapSize n values) suffix (betweenFrame n values leftFrame)
      have h' := ValidatedFields.keepsFrames_outer values.length 0
        (CounterPrepare.copyFrame (12 * (n + 2)) values.length leftFrame) [] _ h
      simpa only [resultTape, hp] using CounterPrepare.keepsFrames_outer (12 * (n + 2)) values.length leftFrame _ h'

def parsedTape (n : Nat) (row : Row n) (suffix : BitString) (leftFrame : List Symbol) : Tape :=
  FixedTransitionLists.parsedTape n (gapSize n row.1) (tailLists row) suffix (betweenFrame n row.1 leftFrame)

def finalFrame (n : Nat) (row : Row n) (leftFrame : List Symbol) : List Symbol :=
  let afterFirst := betweenFrame n row.1 leftFrame
  let afterSecond := FixedTransitionLists.nextFrame n (gapSize n row.1) row.2.1 afterFirst
  let afterThird := FixedTransitionLists.nextFrame n (gapSize n row.2.1) row.2.2.1 afterSecond
  FixedTransitionLists.nextFrame n (gapSize n row.2.2.1) row.2.2.2 afterThird

theorem parsedTape_resume (n : Nat) (row : Row n) (suffix : BitString) (leftFrame : List Symbol) :
    parsedTape n row suffix leftFrame = GapValidatedList.resumeTape (12 * (n + 2))
      (gapSize n row.2.2.2) suffix (finalFrame n row leftFrame) := by rfl

theorem result_success (n : Nat) (input suffix : BitString) (row : Row n) (leftFrame : List Symbol)
    (hp : (rowCode n).parse input = some (row, suffix)) :
    resultTape n input leftFrame = parsedTape n row suffix leftFrame := by
  let middle := PrefixCode.encodeItems (transitionCode n).list (tailLists row) ++ suffix
  have heq : (transitionCode n).list.encode row.1 ++ middle = input := by
    have h := (rowCode n).reconstruct input row suffix hp
    rw [← encode_lists] at h
    simpa only [lists, PrefixCode.encodeItems, List.append_assoc, middle] using h
  have hf : (transitionCode n).list.parse input = some (row.1, middle) := by
    rw [← heq]
    exact (transitionCode n).list.roundtrip row.1 middle
  have hr : PrefixCode.parseItems (transitionCode n).list 3 middle = some (tailLists row, suffix) :=
    PrefixCode.parseItems_encodeItems (transitionCode n).list (tailLists row) suffix
  simpa only [resultTape, hf, parsedTape] using FixedTransitionLists.result_success n 3
    (gapSize n row.1) middle suffix (tailLists row) (betweenFrame n row.1 leftFrame) hr

theorem parsedTape_output (n : Nat) (row : Row n) (suffix : BitString) (leftFrame : List Symbol) :
    readOutput (parsedTape n row suffix leftFrame) = some suffix :=
  FixedTransitionLists.parsedTape_output n (gapSize n row.1) (tailLists row) suffix (betweenFrame n row.1 leftFrame)

theorem betweenFrame_length (n : Nat) (values : List (Transition n)) (leftFrame : List Symbol) :
    (betweenFrame n values leftFrame).length = leftFrame.length + 12 * (n + 2) + 2 * values.length + 3 := by
  simp [betweenFrame, CounterPrepare.copyFrame, CounterPrepare.pair_length]
  omega

theorem parsedTape_left_bound (n : Nat) (row : Row n) (suffix : BitString) (leftFrame : List Symbol) :
    (parsedTape n row suffix leftFrame).left.length ≤
      leftFrame.length + 5 * (12 * (n + 2) + 2) + 2 * ((rowCode n).encode row).length := by
  have h := FixedTransitionLists.parsedTape_left_bound n (gapSize n row.1) (tailLists row) suffix (betweenFrame n row.1 leftFrame)
  rw [betweenFrame_length] at h
  change (parsedTape n row suffix leftFrame).left.length ≤ _ at h
  have heq : ((rowCode n).encode row).length = row.1.length + 1 + gapSize n row.1 +
      (PrefixCode.encodeItems (transitionCode n).list (tailLists row)).length := by
    rw [← encode_lists]
    change ((PrefixCode.encodeNat row.1.length ++ PrefixCode.encodeItems (transitionCode n) row.1) ++
      PrefixCode.encodeItems (transitionCode n).list (tailLists row)).length = _
    simp [gapSize, Nat.add_assoc]
  rw [heq]
  have hlen : (tailLists row).length = 3 := rfl
  rw [hlen] at h
  omega

theorem parsedTape_span_bound (n : Nat) (row : Row n) (suffix : BitString) (leftFrame : List Symbol) :
    tapeSpan (parsedTape n row suffix leftFrame) ≤
      leftFrame.length + 5 * (12 * (n + 2) + 2) + 2 * ((rowCode n).encode row).length + suffix.length + 1 := by
  have hl := parsedTape_left_bound n row suffix leftFrame
  have hr : (parsedTape n row suffix leftFrame).right.length = suffix.length := by
    cases suffix <;> simp [parsedTape, FixedTransitionLists.parsedTape, tailLists,
      GapValidatedList.resumeTape, SegmentScan.fromRight]
  unfold tapeSpan
  rw [hr]
  omega

theorem accepts_iff (n : Nat) (input : BitString) (leftFrame : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start, CounterPrepare.inputTape (12 * (n + 2)) input leftFrame⟩ k).state = .halted .accept) ↔
      ((rowCode n).parse input).isSome = true := by
  obtain ⟨k, _, ht⟩ := run n input leftFrame
  rw [← check_eq_parse]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : check n input = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

/-- Starts directly on the unused suffix of a preceding row. -/
def nextMachine : TM 245 := FixedTransitionLists.machine 4

theorem next_run (n gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 41 * (12 * (n + 2) + gap + input.length + 5) * (12 * (n + 2) + gap + input.length + 5) ∧
      steps nextMachine ⟨.running nextMachine.start, GapValidatedList.resumeTape (12 * (n + 2)) gap input leftFrame⟩ k =
        ⟨.halted (if ((rowCode n).parse input).isSome then .accept else .reject),
          FixedTransitionLists.resultTape n 4 gap input leftFrame⟩ := by
  have ht := FixedTransitionLists.run n 4 gap input leftFrame
  change (∃ k, k ≤ _ ∧ steps nextMachine _ k = ⟨.halted (if check n input then .accept else .reject), _⟩) at ht
  simpa only [check_eq_parse] using ht

theorem next_result_success (n gap : Nat) (input suffix : BitString) (row : Row n) (leftFrame : List Symbol)
    (hp : (rowCode n).parse input = some (row, suffix)) :
    FixedTransitionLists.resultTape n 4 gap input leftFrame = FixedTransitionLists.parsedTape n gap (lists row) suffix leftFrame :=
  FixedTransitionLists.result_success n 4 gap input suffix (lists row) leftFrame (parse_lists n input suffix row hp)

/-- The exact successful first-row tape is an input of the next-row machine,
    including when the following row rejects. -/
theorem following_run (n : Nat) (previous : Row n) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 41 * (12 * (n + 2) + gapSize n previous.2.2.2 + input.length + 5) *
        (12 * (n + 2) + gapSize n previous.2.2.2 + input.length + 5) ∧
      steps nextMachine ⟨.running nextMachine.start, parsedTape n previous input leftFrame⟩ k =
        ⟨.halted (if ((rowCode n).parse input).isSome then .accept else .reject),
          FixedTransitionLists.resultTape n 4 (gapSize n previous.2.2.2) input (finalFrame n previous leftFrame)⟩ := by
  simpa only [parsedTape_resume] using next_run n (gapSize n previous.2.2.2) input (finalFrame n previous leftFrame)

end PNP.Complexity.TransitionRow
