import PNP.Complexity.TransitionRowCounter

/-! A fixed finite controller reads an input-dependent number of canonical
rows. The remaining count is tape data. Every counter decision restores the
row suffix before the controller either reads one row or accepts exhaustion. -/

namespace PNP.Complexity.TransitionRows

open PNP.Strings PNP.TM PNP.TM.Encoding UniversalBoundedNP
open TransitionRowNavigation (listPrefix lastGap protectedFrame)

def counterEmbed (q : Fin 40) : Fin 285 := ⟨q.val, by omega⟩
def rowEmbed (q : Fin 245) : Fin 285 := ⟨40 + q.val, by omega⟩

def counterResume : HaltState → MachineState 285
  | .accept => .running (rowEmbed TransitionRow.nextMachine.start)
  | .reject => .halted .accept

def rowResume : HaltState → MachineState 285
  | .accept => .running (counterEmbed TransitionRowCounter.machine.start)
  | .reject => .halted .reject

def machine : TM 285 where
  start := counterEmbed TransitionRowCounter.machine.start
  transition := fun q s =>
    if h : q.val < 40 then
      let tr := TransitionRowCounter.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState counterEmbed counterResume tr.nextState, tr.write, tr.move⟩
    else
      let tr := TransitionRow.nextMachine.transition ⟨q.val - 40, by omega⟩ s
      ⟨Subroutine.mapState rowEmbed rowResume tr.nextState, tr.write, tr.move⟩

theorem counter_transition (q : Fin 40) (s : Symbol) :
    machine.transition (counterEmbed q) s =
      ⟨Subroutine.mapState counterEmbed counterResume (TransitionRowCounter.machine.transition q s).nextState,
        (TransitionRowCounter.machine.transition q s).write, (TransitionRowCounter.machine.transition q s).move⟩ := by
  simp [machine, counterEmbed, q.isLt]

theorem row_transition (q : Fin 245) (s : Symbol) :
    machine.transition (rowEmbed q) s =
      ⟨Subroutine.mapState rowEmbed rowResume (TransitionRow.nextMachine.transition q s).nextState,
        (TransitionRow.nextMachine.transition q s).write, (TransitionRow.nextMachine.transition q s).move⟩ := by
  simp [machine, rowEmbed, show ¬ 40 + q.val < 40 by omega]

def nextWord (n gap : Nat) (row : Row n) (word : List Symbol) : List Symbol :=
  listPrefix n gap (TransitionRow.lists row) ++ word

def nextGap (n gap : Nat) (row : Row n) : Nat :=
  lastGap n gap (TransitionRow.lists row)

theorem nextWord_safe (n gap : Nat) (row : Row n) (h : FrameRoutes.Safe word) :
    FrameRoutes.Safe (nextWord n gap row word) :=
  (TransitionRowNavigation.listPrefix_safe n gap (TransitionRow.lists row)).append h

theorem lastGap_le (n gap : Nat) (lists : List (List (Transition n))) :
    lastGap n gap lists ≤ gap + (PrefixCode.encodeItems (transitionCode n).list lists).length := by
  induction lists generalizing gap with
  | nil => simp [lastGap, PrefixCode.encodeItems]
  | cons values rest ih =>
      have h := ih (TransitionListPair.gapSize n values)
      have heq : (PrefixCode.encodeItems (transitionCode n).list (values :: rest)).length =
          values.length + 1 + TransitionListPair.gapSize n values +
            (PrefixCode.encodeItems (transitionCode n).list rest).length := by
        simp [PrefixCode.encodeItems, PrefixCode.list, TransitionListPair.gapSize, Nat.add_assoc]
      rw [heq]
      change lastGap n (TransitionListPair.gapSize n values) rest ≤ _
      omega

theorem prefix_space (n gap : Nat) (lists : List (List (Transition n))) :
    (listPrefix n gap lists).length + lastGap n gap lists ≤
      lists.length * (12 * (n + 2) + 2) + gap + 2 * (PrefixCode.encodeItems (transitionCode n).list lists).length := by
  have h := FixedTransitionLists.parsedTape_left_bound n gap lists [] []
  rw [TransitionRowNavigation.parsedTape_eq] at h
  simp only [GapValidatedList.resumeTape, List.map_nil, List.nil_append, SegmentScan.fromRight,
    List.length_cons, List.length_append, List.length_replicate, List.length_nil, Nat.add_zero,
    Nat.add_mul, Nat.one_mul] at h
  omega

theorem next_space (n gap : Nat) (row : Row n) (word : List Symbol) :
    (nextWord n gap row word).length + nextGap n gap row ≤
      word.length + 4 * (12 * (n + 2) + 2) + gap + 2 * ((rowCode n).encode row).length := by
  have h := prefix_space n gap (TransitionRow.lists row)
  rw [TransitionRow.encode_lists] at h
  have hl : (TransitionRow.lists row).length = 4 := rfl
  rw [hl] at h
  simp only [nextWord, nextGap, List.length_append]
  omega

theorem next_input_span (n gap : Nat) (input suffix : BitString) (row : Row n)
    (hp : (rowCode n).parse input = some (row, suffix)) :
    nextGap n gap row + suffix.length ≤ gap + input.length := by
  have h := lastGap_le n gap (TransitionRow.lists row)
  rw [TransitionRow.encode_lists] at h
  have heq := PrefixCode.parsed_length (rowCode n) hp
  change nextGap n gap row ≤ _ at h
  omega

def check (n remaining : Nat) (input : BitString) : Bool :=
  (PrefixCode.parseItems (rowCode n) remaining input).isSome

theorem check_succ (n remaining : Nat) (input suffix : BitString) (row : Row n)
    (hp : (rowCode n).parse input = some (row, suffix)) :
    check n (remaining + 1) input = check n remaining suffix := by
  cases hs : PrefixCode.parseItems (rowCode n) remaining suffix <;>
    simp [check, PrefixCode.parseItems, hp, hs]

def resultTape (n used remaining gap : Nat) (input : BitString) (word older : List Symbol) : Tape :=
  match remaining with
  | 0 => TransitionRowCounter.layout (12 * (n + 2)) gap used 0 input word older
  | remaining + 1 => match (rowCode n).parse input with
    | none => FixedTransitionLists.resultTape n 4 gap input
        (protectedFrame word (OuterCounter.frame (used + 1) remaining older))
    | some (row, suffix) => resultTape n (used + 1) remaining (nextGap n gap row) suffix
        (nextWord n gap row word) older

theorem result_keepsFrames (n used remaining gap : Nat) (input : BitString) (word older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (resultTape n used remaining gap input word older) := by
  induction remaining generalizing used gap input word with
  | zero => exact TransitionRowCounter.layout_keepsFrames _ _ _ _ _ _ _
  | succ remaining ih =>
      cases hp : (rowCode n).parse input with
      | none =>
          simpa only [resultTape, hp] using TransitionRowCounter.keepsFrames_older (used + 1) remaining word older _
            (FixedTransitionLists.result_keepsFrames n 4 gap input
              (protectedFrame word (OuterCounter.frame (used + 1) remaining older)))
      | some parsed =>
          obtain ⟨row, suffix⟩ := parsed
          simpa only [resultTape, hp] using ih (used + 1) (nextGap n gap row) suffix (nextWord n gap row word)

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

/-- Three preserved budgets: retained workspace plus unread encoding, total
counter cells, and the local row-validation size. They charge the complete
counter trips even as successful rows retain additional bound copies. -/
theorem run_capped (n used remaining gap : Nat) (input : BitString) (word older : List Symbol)
    (spaceCap countCap rowCap : Nat) (hword : FrameRoutes.Safe word)
    (hs : word.length + gap + 2 * input.length + remaining * (4 * (12 * (n + 2) + 2)) ≤ spaceCap)
    (hc : used + remaining ≤ countCap)
    (hr : 12 * (n + 2) + gap + input.length + 5 ≤ rowCap) :
    ∃ k, k ≤ (remaining + 1) * (2 * (12 * (n + 2) + spaceCap + countCap) + 35 + 41 * rowCap * rowCap) ∧
      steps machine ⟨.running machine.start,
        TransitionRowCounter.layout (12 * (n + 2)) gap used remaining input word older⟩ k =
        ⟨.halted (if check n remaining input then .accept else .reject),
          resultTape n used remaining gap input word older⟩ := by
  induction remaining generalizing used gap input word with
  | zero =>
      obtain ⟨i, hi, ht⟩ := TransitionRowCounter.empty_run (12 * (n + 2)) gap used input word older (by omega) hword
      obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run TransitionRowCounter.machine machine counterEmbed counterResume
        counter_transition _ _ i .reject ht
      refine ⟨k, ?_, ?_⟩
      · simp only [Nat.zero_add, Nat.one_mul] at hc ⊢
        omega
      · simpa only [machine, counterResume, check, PrefixCode.parseItems, Option.isSome_some,
          ↓reduceIte, resultTape] using hu
  | succ remaining ih =>
      obtain ⟨i, hi, ht⟩ := TransitionRowCounter.consume_run (12 * (n + 2)) gap used remaining input word older (by omega) hword
      obtain ⟨a, ha, hu⟩ := Subroutine.bounded_run TransitionRowCounter.machine machine counterEmbed counterResume
        counter_transition _ _ i .accept ht
      obtain ⟨j, hj, hv⟩ := TransitionRow.next_run n gap input
        (protectedFrame word (OuterCounter.frame (used + 1) remaining older))
      obtain ⟨b, hb, hw⟩ := Subroutine.bounded_run TransitionRow.nextMachine machine rowEmbed rowResume
        row_transition _ _ j (if ((rowCode n).parse input).isSome then .accept else .reject) hv
      have hrow := Nat.mul_le_mul (show 41 * (12 * (n + 2) + gap + input.length + 5) ≤ 41 * rowCap by omega) hr
      have hcost : a + b ≤ 2 * (12 * (n + 2) + spaceCap + countCap) + 35 + 41 * rowCap * rowCap := by omega
      have hab := chain hu hw
      cases hp : (rowCode n).parse input with
      | none =>
          refine ⟨a + b, ?_, ?_⟩
          · exact Nat.le_trans hcost (by
              have h := Nat.mul_le_mul_right
                (2 * (12 * (n + 2) + spaceCap + countCap) + 35 + 41 * rowCap * rowCap)
                (show 1 ≤ remaining + 1 + 1 by omega)
              simpa only [Nat.one_mul] using h)
          · simpa only [counterResume, hp, Option.isSome_none, ↓reduceIte, rowResume,
              check, PrefixCode.parseItems, resultTape] using hab
      | some parsed =>
          obtain ⟨row, suffix⟩ := parsed
          have hexit := TransitionRow.next_result_success n gap input suffix row
            (protectedFrame word (OuterCounter.frame (used + 1) remaining older)) hp
          rw [hexit] at hab
          have hab' : steps machine
              ⟨.running machine.start, TransitionRowCounter.layout (12 * (n + 2)) gap used (remaining + 1) input word older⟩
              (a + b) = ⟨.running machine.start, TransitionRowCounter.layout (12 * (n + 2))
                (nextGap n gap row) (used + 1) remaining suffix (nextWord n gap row word) older⟩ := by
            simpa only [counterResume, hp, Option.isSome_some, ↓reduceIte, rowResume,
              TransitionRowNavigation.parsedTape_eq, TransitionRowCounter.layout,
              protectedFrame, nextWord, nextGap, List.append_assoc] using hab
          have hspace := next_space n gap row word
          have hlen := PrefixCode.parsed_length (rowCode n) hp
          have hinput := next_input_span n gap input suffix row hp
          have hnewspace : (nextWord n gap row word).length + nextGap n gap row + 2 * suffix.length +
              remaining * (4 * (12 * (n + 2) + 2)) ≤ spaceCap := by
            rw [Nat.add_mul, Nat.one_mul] at hs
            omega
          obtain ⟨c, hcc, hz⟩ := ih (used + 1) (nextGap n gap row) suffix (nextWord n gap row word)
            (nextWord_safe n gap row hword) hnewspace (by omega) (by omega)
          refine ⟨a + b + c, ?_, ?_⟩
          · rw [Nat.add_mul, Nat.one_mul]
            omega
          · have hh := chain hab' hz
            simpa only [resultTape, hp, check_succ n remaining input suffix row hp] using hh

def inputSize (n used remaining gap : Nat) (input : BitString) (word : List Symbol) : Nat :=
  12 * (n + 2) + gap + input.length + used + remaining + word.length + 5

private theorem cap_bound (n used remaining gap : Nat) (input : BitString) (word : List Symbol) :
    2 * (12 * (n + 2) +
        (word.length + gap + 2 * input.length + remaining * (4 * (12 * (n + 2) + 2))) +
        (used + remaining)) + 35 +
      41 * (12 * (n + 2) + gap + input.length + 5) * (12 * (n + 2) + gap + input.length + 5) ≤
      64 * inputSize n used remaining gap input word * inputSize n used remaining gap input word := by
  let size := inputSize n used remaining gap input word
  have hs : 5 ≤ size := by unfold size inputSize; omega
  have hlinear : 12 * (n + 2) + word.length + gap + 2 * input.length + used + remaining ≤ 2 * size := by
    unfold size inputSize; omega
  have hproduct : remaining * (4 * (12 * (n + 2) + 2)) ≤ 4 * size * size := by
    calc
      _ ≤ size * (4 * size) := Nat.mul_le_mul
        (by unfold size inputSize; omega) (by unfold size inputSize; omega)
      _ = _ := by simp only [Nat.mul_left_comm, Nat.mul_assoc]
  have hrow := Nat.mul_le_mul
    (show 41 * (12 * (n + 2) + gap + input.length + 5) ≤ 41 * size by unfold size inputSize; omega)
    (show 12 * (n + 2) + gap + input.length + 5 ≤ size by unfold size inputSize; omega)
  have hsq := Nat.mul_le_mul_left size (show 1 ≤ size by omega)
  have hmin := Nat.mul_le_mul hs hs
  simp only [Nat.mul_one, Nat.mul_assoc] at hproduct hrow hsq hmin ⊢
  change _ ≤ 64 * (size * size)
  omega

theorem run (n used remaining gap : Nat) (input : BitString) (word older : List Symbol)
    (hword : FrameRoutes.Safe word) :
    ∃ k, k ≤ 64 * (remaining + 1) * inputSize n used remaining gap input word * inputSize n used remaining gap input word ∧
      steps machine ⟨.running machine.start,
        TransitionRowCounter.layout (12 * (n + 2)) gap used remaining input word older⟩ k =
        ⟨.halted (if check n remaining input then .accept else .reject),
          resultTape n used remaining gap input word older⟩ := by
  obtain ⟨k, hk, ht⟩ := run_capped n used remaining gap input word older
    (word.length + gap + 2 * input.length + remaining * (4 * (12 * (n + 2) + 2)))
    (used + remaining) (12 * (n + 2) + gap + input.length + 5) hword (by omega) (by omega) (by omega)
  have hb := Nat.mul_le_mul_left (remaining + 1) (cap_bound n used remaining gap input word)
  refine ⟨k, Nat.le_trans hk ?_, ht⟩
  simpa only [Nat.mul_assoc, Nat.mul_left_comm] using hb

theorem run_cubic (n used remaining gap : Nat) (input : BitString) (word older : List Symbol)
    (hword : FrameRoutes.Safe word) :
    ∃ k, k ≤ 64 * inputSize n used remaining gap input word * inputSize n used remaining gap input word *
        inputSize n used remaining gap input word ∧
      steps machine ⟨.running machine.start,
        TransitionRowCounter.layout (12 * (n + 2)) gap used remaining input word older⟩ k =
        ⟨.halted (if check n remaining input then .accept else .reject),
          resultTape n used remaining gap input word older⟩ := by
  obtain ⟨k, hk, ht⟩ := run n used remaining gap input word older hword
  have h := Nat.mul_le_mul_right (inputSize n used remaining gap input word)
    (Nat.mul_le_mul_right (inputSize n used remaining gap input word)
      (show 64 * (remaining + 1) ≤ 64 * inputSize n used remaining gap input word by unfold inputSize; omega))
  exact ⟨k, Nat.le_trans hk h, ht⟩

def parsedTape (n used gap : Nat) (rows : List (Row n)) (suffix : BitString) (word older : List Symbol) : Tape :=
  match rows with
  | [] => TransitionRowCounter.layout (12 * (n + 2)) gap used 0 suffix word older
  | row :: rows => parsedTape n (used + 1) (nextGap n gap row) rows suffix (nextWord n gap row word) older

theorem result_encode (n used gap : Nat) (rows : List (Row n)) (suffix : BitString) (word older : List Symbol) :
    resultTape n used rows.length gap (PrefixCode.encodeItems (rowCode n) rows ++ suffix) word older =
      parsedTape n used gap rows suffix word older := by
  induction rows generalizing used gap word with
  | nil => rfl
  | cons row rows ih =>
      simp only [List.length_cons, resultTape, PrefixCode.encodeItems, List.append_assoc, (rowCode n).roundtrip]
      exact ih (used + 1) (nextGap n gap row) (nextWord n gap row word)

theorem result_success (n used remaining gap : Nat) (input suffix : BitString)
    (rows : List (Row n)) (word older : List Symbol)
    (hp : PrefixCode.parseItems (rowCode n) remaining input = some (rows, suffix)) :
    resultTape n used remaining gap input word older = parsedTape n used gap rows suffix word older := by
  obtain ⟨hc, hi⟩ := PrefixCode.parseItems_spec (rowCode n) remaining input rows suffix hp
  rw [← hc, ← hi]
  exact result_encode n used gap rows suffix word older

theorem parsedTape_output (n used gap : Nat) (rows : List (Row n)) (suffix : BitString) (word older : List Symbol) :
    readOutput (parsedTape n used gap rows suffix word older) = some suffix := by
  induction rows generalizing used gap word with
  | nil =>
      have heq : (parsedTape n used gap [] suffix word older).head :: (parsedTape n used gap [] suffix word older).right =
          suffix.map bitToSymbol ++ [.blank] := by cases suffix <;> rfl
      rw [readOutput, heq]
      exact readBits_map_blank suffix []
  | cons row rows ih => exact ih (used + 1) (nextGap n gap row) (nextWord n gap row word)

theorem parsedTape_span_bound (n used gap : Nat) (rows : List (Row n)) (suffix : BitString) (word older : List Symbol) :
    tapeSpan (parsedTape n used gap rows suffix word older) ≤
      12 * (n + 2) + word.length + gap + used + rows.length + older.length + 9 +
        rows.length * (4 * (12 * (n + 2) + 2)) + 2 * (PrefixCode.encodeItems (rowCode n) rows).length + suffix.length := by
  induction rows generalizing used gap word with
  | nil =>
      cases suffix <;> simp [parsedTape, TransitionRowCounter.layout, GapValidatedList.resumeTape,
        protectedFrame, OuterCounter.frame, TripleMark.delimiter, SegmentScan.fromRight,
        tapeSpan, PrefixCode.encodeItems] <;> omega
  | cons row rows ih =>
      have h := ih (used + 1) (nextGap n gap row) (nextWord n gap row word)
      have hs := next_space n gap row word
      change tapeSpan (parsedTape n (used + 1) (nextGap n gap row) rows suffix (nextWord n gap row word) older) ≤ _
      simp only [List.length_cons, PrefixCode.encodeItems, List.length_append, Nat.add_mul, Nat.one_mul]
      omega

theorem result_span_bound (n used remaining gap : Nat) (input suffix : BitString)
    (rows : List (Row n)) (word older : List Symbol)
    (hp : PrefixCode.parseItems (rowCode n) remaining input = some (rows, suffix)) :
    tapeSpan (resultTape n used remaining gap input word older) ≤
      older.length + inputSize n used remaining gap input word + input.length +
        remaining * (4 * (12 * (n + 2) + 2)) + 4 := by
  rw [result_success n used remaining gap input suffix rows word older hp]
  have h := parsedTape_span_bound n used gap rows suffix word older
  obtain ⟨hc, hi⟩ := PrefixCode.parseItems_spec (rowCode n) remaining input rows suffix hp
  have hlen := congrArg List.length hi
  simp only [List.length_append] at hlen
  rw [hc] at h
  unfold inputSize
  omega

theorem parsed_run (n used remaining gap : Nat) (input suffix : BitString)
    (rows : List (Row n)) (word older : List Symbol) (hword : FrameRoutes.Safe word)
    (hp : PrefixCode.parseItems (rowCode n) remaining input = some (rows, suffix)) :
    ∃ k, k ≤ 64 * inputSize n used remaining gap input word * inputSize n used remaining gap input word *
        inputSize n used remaining gap input word ∧
      steps machine ⟨.running machine.start,
        TransitionRowCounter.layout (12 * (n + 2)) gap used remaining input word older⟩ k =
        ⟨.halted .accept, parsedTape n used gap rows suffix word older⟩ := by
  obtain ⟨k, hk, ht⟩ := run_cubic n used remaining gap input word older hword
  refine ⟨k, hk, ?_⟩
  simpa only [check, hp, Option.isSome_some, ↓reduceIte,
    result_success n used remaining gap input suffix rows word older hp] using ht

theorem accepts_iff (n used remaining gap : Nat) (input : BitString) (word older : List Symbol)
    (hword : FrameRoutes.Safe word) :
    (∃ k, (steps machine ⟨.running machine.start,
      TransitionRowCounter.layout (12 * (n + 2)) gap used remaining input word older⟩ k).state = .halted .accept) ↔
      (PrefixCode.parseItems (rowCode n) remaining input).isSome = true := by
  obtain ⟨k, _, ht⟩ := run n used remaining gap input word older hword
  change _ ↔ check n remaining input = true
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : check n remaining input = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

end PNP.Complexity.TransitionRows
