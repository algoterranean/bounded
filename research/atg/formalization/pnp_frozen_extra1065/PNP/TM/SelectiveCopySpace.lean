import PNP.TM.SelectiveReverseCopy
import PNP.TM.ReserveCopySpace

/-! Allocate one destination cell per source bit, skipping and retaining source
blanks. The following suffix is binary. A temporary source mark is restored
after each insertion, and no source or payload capacity is supplied. -/

namespace PNP.TM.SelectiveCopySpace

open PNP.Strings SegmentScan
open SparseWord (Word symbol bits)

def seekSource (b : Bool) : Fin 27 := if b then 2 else 1
def seekGap (b : Bool) : Fin 27 := if b then 4 else 3

/-- `none` as a mode is initialization; `some b` remembers the source bit.
    `none` as the carried value is the moving mark. -/
def carryState (mode carry : Option Bool) : Fin 27 :=
  match mode, carry with
  | some false, none => 5 | some false, some false => 6 | some false, some true => 7
  | some true, none => 8 | some true, some false => 9 | some true, some true => 10
  | none, none => 11 | none, some false => 12 | none, some true => 13

def carrySymbol : Option Bool → Symbol
  | none => .mark
  | some b => bitToSymbol b

def returnTail : Option Bool → Fin 27
  | some false => 14 | some true => 15 | none => 16

def returnGap (b : Bool) : Fin 27 := if b then 18 else 17
def restoreSource (b : Bool) : Fin 27 := if b then 20 else 19
def afterTail : Option Bool → Fin 27
  | none => 25
  | some b => returnGap b

private def carryTransition (mode carry : Option Bool) (s : Symbol) : Transition 27 :=
  match s with
  | .zero => ⟨.running (carryState mode (some false)), carrySymbol carry, .right⟩
  | .one => ⟨.running (carryState mode (some true)), carrySymbol carry, .right⟩
  | .blank => ⟨.running (returnTail mode), carrySymbol carry, .stay⟩
  | .mark => ⟨.halted .reject, .mark, .stay⟩

def machine : TM 27 where
  start := 24
  transition := fun q s =>
    match q.val, s with
    | 0, .zero => ⟨.running 1, .mark, .right⟩
    | 0, .one => ⟨.running 2, .mark, .right⟩
    | 0, .blank => ⟨.running 0, .blank, .right⟩
    | 0, .mark => ⟨.running 21, .mark, .right⟩
    | 1, .zero | 1, .one | 1, .blank => ⟨.running 1, s, .right⟩
    | 2, .zero | 2, .one | 2, .blank => ⟨.running 2, s, .right⟩
    | 1, .mark => ⟨.running 3, .mark, .right⟩
    | 2, .mark => ⟨.running 4, .mark, .right⟩
    | 3, .blank => ⟨.running 3, .blank, .right⟩
    | 4, .blank => ⟨.running 4, .blank, .right⟩
    | 3, .mark => ⟨.running 5, .blank, .right⟩
    | 4, .mark => ⟨.running 8, .blank, .right⟩
    | 5, _ => carryTransition (some false) none s
    | 6, _ => carryTransition (some false) (some false) s
    | 7, _ => carryTransition (some false) (some true) s
    | 8, _ => carryTransition (some true) none s
    | 9, _ => carryTransition (some true) (some false) s
    | 10, _ => carryTransition (some true) (some true) s
    | 11, _ => carryTransition none none s
    | 12, _ => carryTransition none (some false) s
    | 13, _ => carryTransition none (some true) s
    | 14, .zero | 14, .one => ⟨.running 14, s, .left⟩
    | 15, .zero | 15, .one => ⟨.running 15, s, .left⟩
    | 16, .zero | 16, .one => ⟨.running 16, s, .left⟩
    | 14, .mark => ⟨.running 17, .mark, .left⟩
    | 15, .mark => ⟨.running 18, .mark, .left⟩
    | 16, .mark => ⟨.running 25, .mark, .left⟩
    | 17, .blank => ⟨.running 17, .blank, .left⟩
    | 18, .blank => ⟨.running 18, .blank, .left⟩
    | 17, .mark => ⟨.running 19, .mark, .left⟩
    | 18, .mark => ⟨.running 20, .mark, .left⟩
    | 19, .zero | 19, .one | 19, .blank => ⟨.running 19, s, .left⟩
    | 20, .zero | 20, .one | 20, .blank => ⟨.running 20, s, .left⟩
    | 19, .mark => ⟨.running 0, .zero, .right⟩
    | 20, .mark => ⟨.running 0, .one, .right⟩
    | 21, .blank => ⟨.running 21, .blank, .right⟩
    | 21, .mark => ⟨.running 22, .blank, .left⟩
    | 22, .blank => ⟨.running 22, .blank, .left⟩
    | 22, .mark => ⟨.running 23, .mark, .left⟩
    | 23, .zero | 23, .one | 23, .blank => ⟨.running 23, s, .left⟩
    | 23, .mark => ⟨.halted .accept, .mark, .right⟩
    | 24, .zero | 24, .one | 24, .blank => ⟨.running 24, s, .right⟩
    | 24, .mark => ⟨.running 11, .mark, .right⟩
    | 25, .mark => ⟨.running 26, .mark, .left⟩
    | 26, .zero | 26, .one | 26, .blank => ⟨.running 26, s, .left⟩
    | 26, .mark => ⟨.running 0, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def inputTape (source : Word) (suffix : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame) (source.map symbol ++ .mark :: suffix.map bitToSymbol)

def layout (pre rest : Word) (suffix : BitString) (gap : Nat) (leftFrame : List Symbol) : Tape :=
  fromRight ((pre.map symbol).reverse ++ .mark :: leftFrame)
    (rest.map symbol ++ .mark :: (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol))

def reservedTape (source : Word) (suffix : BitString) (gap : Nat) (leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame)
    (source.map symbol ++ .mark :: (List.replicate (gap + 1) .blank ++ suffix.map bitToSymbol))

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem scan_bits_right (q : Fin 27) (word : BitString) (left rest : List Symbol)
    (hq : ∀ b, machine.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .right⟩) :
    steps machine ⟨.running q, fromRight left (word.map bitToSymbol ++ rest)⟩ word.length =
      ⟨.running q, fromRight ((word.map bitToSymbol).reverse ++ left) rest⟩ := by
  simpa using scan_right machine q id (word.map bitToSymbol) left rest (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; exact hq b)

private theorem scan_bits_left (q : Fin 27) (word : BitString) (left rest : List Symbol)
    (hq : ∀ b, machine.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .left⟩) :
    steps machine ⟨.running q, fromLeft ((word.map bitToSymbol).reverse ++ left) rest⟩ word.length =
      ⟨.running q, fromLeft left (word.map bitToSymbol ++ rest)⟩ := by
  simpa using scan_left machine q id (word.map bitToSymbol).reverse left rest (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); exact hq b)

private theorem scan_blanks_right (q : Fin 27) (gap : Nat) (left rest : List Symbol)
    (hq : machine.transition q .blank = ⟨.running q, .blank, .right⟩) :
    steps machine ⟨.running q, fromRight left (List.replicate gap .blank ++ rest)⟩ gap =
      ⟨.running q, fromRight (List.replicate gap .blank ++ left) rest⟩ := by
  simpa using scan_right machine q id (List.replicate gap .blank) left rest (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; exact hq)

private theorem scan_blanks_left (q : Fin 27) (gap : Nat) (left rest : List Symbol)
    (hq : machine.transition q .blank = ⟨.running q, .blank, .left⟩) :
    steps machine ⟨.running q, fromLeft (List.replicate gap .blank ++ left) rest⟩ gap =
      ⟨.running q, fromLeft left (List.replicate gap .blank ++ rest)⟩ := by
  simpa using scan_left machine q id (List.replicate gap .blank) left rest (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; exact hq)

private theorem carry_transition (mode carry : Option Bool) (s : Symbol) :
    machine.transition (carryState mode carry) s = carryTransition mode carry s := by
  cases mode with
  | none => cases carry with
    | none => rfl
    | some b => cases b <;> rfl
  | some b => cases b <;> cases carry with
    | none => rfl
    | some b => cases b <;> rfl

/-- Shift every suffix bit right, depositing the last carried symbol in the
    implicit blank cell. No preexisting scratch list appears in this theorem. -/
theorem ripple (mode carry : Option Bool) (suffix : BitString) (left : List Symbol) :
    steps machine ⟨.running (carryState mode carry), fromRight left (suffix.map bitToSymbol)⟩
      (suffix.length + 1) =
      ⟨.running (returnTail mode),
        fromLeft ((suffix.map bitToSymbol).reverse ++ carrySymbol carry :: left) []⟩ := by
  induction suffix generalizing carry left with
  | nil =>
      simp [steps_succ, steps_zero, step, fromRight, fromLeft, Tape.read,
        carry_transition, carryTransition, Tape.write, applyMove]
  | cons b suffix ih =>
      have hstep := step_right machine (carryState mode carry) (bitToSymbol b) (carrySymbol carry)
        (.running (carryState mode (some b))) left (suffix.map bitToSymbol) (by
          rw [carry_transition]; cases b <;> rfl)
      have ht := chain (j := 1) hstep (ih (some b) (carrySymbol carry :: left))
      simpa [List.reverse_cons, List.append_assoc, carrySymbol, Nat.add_comm] using ht

/-- Insert a mark before the entire binary suffix and return one cell to its
    left. The old left segment is preserved, and the suffix shifts by one. -/
theorem insert_mark (mode : Option Bool) (suffix : BitString) (left : List Symbol) :
    steps machine ⟨.running (carryState mode none), fromRight left (suffix.map bitToSymbol)⟩
      (2 * suffix.length + 2) =
      ⟨.running (afterTail mode), fromLeft left (.mark :: suffix.map bitToSymbol)⟩ := by
  have hback := scan_bits_left (returnTail mode) suffix (.mark :: left) [] (by
    intro b
    cases mode with
    | none => cases b <;> rfl
    | some a => cases a <;> cases b <;> rfl)
  have hmark := step_fromLeft machine (returnTail mode) .mark .mark (.running (afterTail mode))
    left (suffix.map bitToSymbol) (by cases mode with
      | none => rfl
      | some b => cases b <;> rfl)
  simp only [List.append_nil] at hback
  have ht := chain (chain (ripple mode none suffix left) hback) (k := 1) hmark
  have htime : suffix.length + 1 + suffix.length + 1 = 2 * suffix.length + 2 := by omega
  rw [htime] at ht
  exact ht

/-- Create the moving cursor by inserting one mark before the suffix, then
    return to the source's left anchor. -/
theorem setup_cursor (source : Word) (suffix : BitString) (leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, inputTape source suffix leftFrame⟩
      (2 * source.length + 2 * suffix.length + 5) =
      ⟨.running 0, layout [] source suffix 0 leftFrame⟩ := by
  have hscan := SparseWord.scan_right machine 24 source (.mark :: leftFrame) (.mark :: suffix.map bitToSymbol)
    (by intro a; cases a with | none => rfl | some b => cases b <;> rfl)
  have hsep := step_right machine 24 .mark .mark (.running (carryState none none))
    ((source.map symbol).reverse ++ .mark :: leftFrame) (suffix.map bitToSymbol) rfl
  have hinsert := insert_mark none suffix (.mark :: ((source.map symbol).reverse ++ .mark :: leftFrame))
  have hbackSep := step_fromLeft machine 25 .mark .mark (.running 26)
    ((source.map symbol).reverse ++ .mark :: leftFrame) (.mark :: suffix.map bitToSymbol) rfl
  have hback := SparseWord.scan_left machine 26 source (.mark :: leftFrame) (.mark :: .mark :: suffix.map bitToSymbol)
    (by intro a; cases a with | none => rfl | some b => cases b <;> rfl)
  have hhome := step_right machine 26 .mark .mark (.running 0) leftFrame
    (source.map symbol ++ .mark :: .mark :: suffix.map bitToSymbol) rfl
  have ht := chain (chain (chain (chain (chain hscan (k := 1) hsep) hinsert)
    (k := 1) hbackSep) hback) (k := 1) hhome
  have htime : source.length + 1 + (2 * suffix.length + 2) + 1 + source.length + 1 =
      2 * source.length + 2 * suffix.length + 5 := by omega
  rw [htime] at ht
  exact ht

/-- One source bit creates one new blank before the moving cursor. All
    following bits are shifted right, and the temporary source hole is restored. -/
theorem reserve_bit (pre rest : Word) (suffix : BitString) (b : Bool) (gap : Nat)
    (leftFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre (some b :: rest) suffix gap leftFrame⟩
      (2 * (rest.length + gap + suffix.length) + 8) =
      ⟨.running 0, layout (pre ++ [some b]) rest suffix (gap + 1) leftFrame⟩ := by
  let sourceLeft := (pre.map symbol).reverse ++ .mark :: leftFrame
  let gapLeft := .mark :: ((rest.map symbol).reverse ++ .mark :: sourceLeft)
  have hstart := step_right machine 0 (bitToSymbol b) .mark (.running (seekSource b)) sourceLeft
    (rest.map symbol ++ .mark :: (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol))
    (by cases b <;> rfl)
  have hsource := SparseWord.scan_right machine (seekSource b) rest (.mark :: sourceLeft)
    (.mark :: (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol))
    (by intro a; cases b <;> cases a with | none => rfl | some a => cases a <;> rfl)
  have hsep := step_right machine (seekSource b) .mark .mark (.running (seekGap b))
    ((rest.map symbol).reverse ++ .mark :: sourceLeft)
    (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol) (by cases b <;> rfl)
  have hgap := scan_blanks_right (seekGap b) gap gapLeft (.mark :: suffix.map bitToSymbol)
    (by cases b <;> rfl)
  have hcursor := step_right machine (seekGap b) .mark .blank (.running (carryState (some b) none))
    (List.replicate gap .blank ++ gapLeft) (suffix.map bitToSymbol) (by cases b <;> rfl)
  have hinsert := insert_mark (some b) suffix (.blank :: (List.replicate gap .blank ++ gapLeft))
  have hbackGap := scan_blanks_left (returnGap b) (gap + 1) gapLeft (.mark :: suffix.map bitToSymbol)
    (by cases b <;> rfl)
  have hbackSep := step_fromLeft machine (returnGap b) .mark .mark (.running (restoreSource b))
    ((rest.map symbol).reverse ++ .mark :: sourceLeft)
    (List.replicate (gap + 1) .blank ++ .mark :: suffix.map bitToSymbol) (by cases b <;> rfl)
  have hbackSource := SparseWord.scan_left machine (restoreSource b) rest (.mark :: sourceLeft)
    (.mark :: (List.replicate (gap + 1) .blank ++ .mark :: suffix.map bitToSymbol))
    (by intro a; cases b <;> cases a with | none => rfl | some a => cases a <;> rfl)
  have hrestore := step_right machine (restoreSource b) .mark (bitToSymbol b) (.running 0) sourceLeft
    (rest.map symbol ++ .mark :: (List.replicate (gap + 1) .blank ++ .mark :: suffix.map bitToSymbol))
    (by cases b <;> rfl)
  have hforward := chain (chain (chain (j := 1) hstart hsource) (k := 1) hsep) hgap
  have hshift := chain (chain hforward (k := 1) hcursor) hinsert
  have hbackGap' : steps machine
      ⟨.running (afterTail (some b)), fromLeft (.blank :: (List.replicate gap .blank ++ gapLeft))
        (.mark :: suffix.map bitToSymbol)⟩ (gap + 1) =
      ⟨.running (returnGap b), fromLeft gapLeft
        (List.replicate (gap + 1) .blank ++ .mark :: suffix.map bitToSymbol)⟩ := by
    simpa [afterTail, List.replicate_succ] using hbackGap
  have ht := chain (chain (chain (chain hshift hbackGap') (k := 1) hbackSep) hbackSource)
    (k := 1) hrestore
  have htime : 1 + rest.length + 1 + gap + 1 + (2 * suffix.length + 2) + (gap + 1) +
      1 + rest.length + 1 = 2 * (rest.length + gap + suffix.length) + 8 := by omega
  rw [htime] at ht
  simpa [layout, symbol, sourceLeft, List.map_append, List.reverse_append, List.append_assoc] using ht


theorem skip_blank (pre rest : Word) (suffix : BitString) (gap : Nat) (leftFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre (none :: rest) suffix gap leftFrame⟩ 1 =
      ⟨.running 0, layout (pre ++ [none]) rest suffix gap leftFrame⟩ := by
  have ht := step_right machine 0 .blank .blank (.running 0)
    ((pre.map symbol).reverse ++ .mark :: leftFrame)
    (rest.map symbol ++ .mark :: (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol)) rfl
  simpa [layout, symbol, List.reverse_append, List.append_assoc] using ht

theorem reserve_to_end (pre rest : Word) (suffix : BitString) (gap : Nat) (leftFrame : List Symbol) :
    ∃ k, k ≤ rest.length * (2 * (rest.length + gap + suffix.length) + 6) ∧
      steps machine ⟨.running 0, layout pre rest suffix gap leftFrame⟩ k =
        ⟨.running 0, layout (pre ++ rest) [] suffix (gap + (bits rest).length) leftFrame⟩ := by
  induction rest generalizing pre gap with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a rest ih =>
      cases a with
      | none =>
          obtain ⟨k, hk, ht⟩ := ih (pre ++ [none]) gap
          have hm := Nat.mul_le_mul_left rest.length
            (show 2 * (rest.length + gap + suffix.length) + 6 ≤
              2 * ((none :: rest).length + gap + suffix.length) + 6 by simp; omega)
          refine ⟨1 + k, ?_, ?_⟩
          · have hb := Nat.le_trans hk hm
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hb ⊢
            omega
          · simpa [List.append_assoc] using chain (skip_blank pre rest suffix gap leftFrame) ht
      | some b =>
          obtain ⟨k, hk, ht⟩ := ih (pre ++ [some b]) (gap + 1)
          refine ⟨2 * (rest.length + gap + suffix.length) + 8 + k, ?_, ?_⟩
          · have hlen : rest.length + (gap + 1) + suffix.length =
                (some b :: rest).length + gap + suffix.length := by simp; omega
            rw [hlen] at hk
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hk ⊢
            omega
          · simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              chain (reserve_bit pre rest suffix b gap leftFrame) ht

/-- Turn the moving cursor into the spare terminating blank and return to
    the source start, preserving the complete newly created scratch region. -/
theorem finish (source : Word) (suffix : BitString) (gap : Nat) (leftFrame : List Symbol) :
    steps machine ⟨.running 0, layout source [] suffix gap leftFrame⟩
      (2 * gap + source.length + 4) =
      ⟨.halted .accept, reservedTape source suffix gap leftFrame⟩ := by
  let sourceLeft := (source.map symbol).reverse ++ .mark :: leftFrame
  have hsep := step_right machine 0 .mark .mark (.running 21) sourceLeft
    (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol) rfl
  have hgap := scan_blanks_right 21 gap (.mark :: sourceLeft) (.mark :: suffix.map bitToSymbol) rfl
  have hcursor := step_left machine 21 .mark .blank (.running 22)
    (List.replicate gap .blank ++ .mark :: sourceLeft) (suffix.map bitToSymbol) rfl
  have hbackGap := scan_blanks_left 22 gap (.mark :: sourceLeft) (.blank :: suffix.map bitToSymbol) rfl
  have hbackSep := step_fromLeft machine 22 .mark .mark (.running 23) sourceLeft
    (List.replicate gap .blank ++ .blank :: suffix.map bitToSymbol) rfl
  have hbackSource := SparseWord.scan_left machine 23 source (.mark :: leftFrame)
    (.mark :: (List.replicate gap .blank ++ .blank :: suffix.map bitToSymbol))
    (by intro a; cases a with | none => rfl | some b => cases b <;> rfl)
  have hhome := step_right machine 23 .mark .mark (.halted .accept) leftFrame
    (source.map symbol ++ .mark :: (List.replicate gap .blank ++ .blank :: suffix.map bitToSymbol)) rfl
  have ht := chain (chain (chain (chain (chain (chain (j := 1) hsep hgap) (k := 1) hcursor)
    hbackGap) (k := 1) hbackSep) hbackSource) (k := 1) hhome
  have htime : 1 + gap + 1 + gap + 1 + source.length + 1 = 2 * gap + source.length + 4 := by omega
  rw [htime] at ht
  simpa [layout, reservedTape, sourceLeft, List.replicate_succ', List.append_assoc] using ht

def reserveTime (sourceSize suffixSize : Nat) : Nat :=
  sourceSize * (2 * (sourceSize + suffixSize) + 6) + 5 * sourceSize + 2 * suffixSize + 9


theorem reserve_run (source : Word) (suffix : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ reserveTime source.length suffix.length ∧
      steps machine ⟨.running machine.start, inputTape source suffix leftFrame⟩ k =
        ⟨.halted .accept, SelectiveReverseCopy.inputTape source 1 leftFrame (suffix.map bitToSymbol)⟩ := by
  obtain ⟨j, hj, ht⟩ := reserve_to_end [] source suffix 0 leftFrame
  simp only [List.nil_append, Nat.zero_add, Nat.add_zero] at hj ht
  refine ⟨(2 * source.length + 2 * suffix.length + 5) + j + (2 * (bits source).length + source.length + 4), ?_, ?_⟩
  · have hb := SparseWord.bits_length_le source
    unfold reserveTime
    omega
  · exact chain (chain (setup_cursor source suffix leftFrame) ht)
      (finish source suffix (bits source).length leftFrame)

/-- The same input with an explicitly stored trailing blank. This is the
    representation produced by the state-bound constructor. -/
def explicitInputTape (source : Word) (suffix : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame)
    (source.map symbol ++ .mark :: (suffix.map bitToSymbol ++ [.blank]))

theorem ripple_explicit (mode carry : Option Bool) (suffix : BitString) (left : List Symbol) :
    steps machine ⟨.running (carryState mode carry), fromRight left (suffix.map bitToSymbol ++ [.blank])⟩
      (suffix.length + 1) =
      ⟨.running (returnTail mode), fromLeft ((suffix.map bitToSymbol).reverse ++ carrySymbol carry :: left) []⟩ := by
  induction suffix generalizing carry left with
  | nil => exact ripple mode carry [] left
  | cons b suffix ih =>
      have hs := step_right machine (carryState mode carry) (bitToSymbol b) (carrySymbol carry)
        (.running (carryState mode (some b))) left (suffix.map bitToSymbol ++ [.blank]) (by
          rw [carry_transition]; cases b <;> rfl)
      have ht := chain (j := 1) hs (ih (some b) (carrySymbol carry :: left))
      simpa [List.reverse_cons, List.append_assoc, carrySymbol, Nat.add_comm] using ht

theorem insert_mark_explicit (mode : Option Bool) (suffix : BitString) (left : List Symbol) :
    steps machine ⟨.running (carryState mode none), fromRight left (suffix.map bitToSymbol ++ [.blank])⟩
      (2 * suffix.length + 2) =
      ⟨.running (afterTail mode), fromLeft left (.mark :: suffix.map bitToSymbol)⟩ := by
  have hback := scan_bits_left (returnTail mode) suffix (.mark :: left) [] (by
    intro b
    cases mode with
    | none => cases b <;> rfl
    | some a => cases a <;> cases b <;> rfl)
  have hmark := step_fromLeft machine (returnTail mode) .mark .mark (.running (afterTail mode))
    left (suffix.map bitToSymbol) (by cases mode with
      | none => rfl
      | some b => cases b <;> rfl)
  simp only [List.append_nil] at hback
  have ht := chain (chain (ripple_explicit mode none suffix left) hback) (k := 1) hmark
  have htime : suffix.length + 1 + suffix.length + 1 = 2 * suffix.length + 2 := by omega
  rwa [htime] at ht

theorem setup_cursor_explicit (source : Word) (suffix : BitString) (leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, explicitInputTape source suffix leftFrame⟩
      (2 * source.length + 2 * suffix.length + 5) =
      ⟨.running 0, layout [] source suffix 0 leftFrame⟩ := by
  have hscan := SparseWord.scan_right machine 24 source (.mark :: leftFrame)
    (.mark :: (suffix.map bitToSymbol ++ [.blank])) (by intro a; cases a with | none => rfl | some b => cases b <;> rfl)
  have hsep := step_right machine 24 .mark .mark (.running (carryState none none))
    ((source.map symbol).reverse ++ .mark :: leftFrame) (suffix.map bitToSymbol ++ [.blank]) rfl
  have hinsert := insert_mark_explicit none suffix (.mark :: ((source.map symbol).reverse ++ .mark :: leftFrame))
  have hbackSep := step_fromLeft machine 25 .mark .mark (.running 26)
    ((source.map symbol).reverse ++ .mark :: leftFrame) (.mark :: suffix.map bitToSymbol) rfl
  have hback := SparseWord.scan_left machine 26 source (.mark :: leftFrame) (.mark :: .mark :: suffix.map bitToSymbol)
    (by intro a; cases a with | none => rfl | some b => cases b <;> rfl)
  have hhome := step_right machine 26 .mark .mark (.running 0) leftFrame
    (source.map symbol ++ .mark :: .mark :: suffix.map bitToSymbol) rfl
  have ht := chain (chain (chain (chain (chain hscan (k := 1) hsep) hinsert)
    (k := 1) hbackSep) hback) (k := 1) hhome
  have htime : source.length + 1 + (2 * suffix.length + 2) + 1 + source.length + 1 =
      2 * source.length + 2 * suffix.length + 5 := by omega
  rwa [htime] at ht


theorem reserve_explicit_run (source : Word) (suffix : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ reserveTime source.length suffix.length ∧
      steps machine ⟨.running machine.start, explicitInputTape source suffix leftFrame⟩ k =
        ⟨.halted .accept, SelectiveReverseCopy.inputTape source 1 leftFrame (suffix.map bitToSymbol)⟩ := by
  obtain ⟨j, hj, ht⟩ := reserve_to_end [] source suffix 0 leftFrame
  simp only [List.nil_append, Nat.zero_add, Nat.add_zero] at hj ht
  refine ⟨(2 * source.length + 2 * suffix.length + 5) + j + (2 * (bits source).length + source.length + 4), ?_, ?_⟩
  · have hb := SparseWord.bits_length_le source
    unfold reserveTime
    omega
  · exact chain (chain (setup_cursor_explicit source suffix leftFrame) ht)
      (finish source suffix (bits source).length leftFrame)

def copyMachine : TM 38 := seq machine SelectiveReverseCopy.machine

theorem copy_run (source : Word) (suffix : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 6 * (source.length + suffix.length + 4) * (source.length + suffix.length + 4) ∧
      steps copyMachine ⟨.running copyMachine.start, explicitInputTape source suffix leftFrame⟩ k =
        ⟨.halted .accept, SelectiveReverseCopy.copiedTape source 1 leftFrame (suffix.map bitToSymbol)⟩ := by
  obtain ⟨i, hi, ht⟩ := reserve_explicit_run source suffix leftFrame
  obtain ⟨j, hj, hu⟩ := SelectiveReverseCopy.copy_run source 1 leftFrame (suffix.map bitToSymbol)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs machine SelectiveReverseCopy.machine _ _ _ i j .accept ht hu
  refine ⟨k, Nat.le_trans hk ?_, hv⟩
  let size := source.length + suffix.length
  have ha := Nat.mul_le_mul (show source.length ≤ size by omega)
    (show 2 * (source.length + suffix.length) + 6 ≤ 2 * size + 6 by omega)
  have hb := Nat.mul_le_mul (show 4 * source.length ≤ 4 * size by omega)
    (show source.length ≤ size by omega)
  have hsum : i + j ≤ size * (2 * size + 6) + 4 * size * size + 18 * size + 12 := by
    unfold reserveTime at hi
    omega
  have heq : source.length + suffix.length + 4 = size + 4 := by omega
  rw [heq]
  refine Nat.le_trans hsum ?_
  simp only [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
  rw [Nat.mul_comm size 2]
  simp only [Nat.mul_assoc]
  omega

end PNP.TM.SelectiveCopySpace
