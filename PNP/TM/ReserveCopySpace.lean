import PNP.TM.BinaryCopy
import PNP.TM.BoundedComposition

/-!
# Reserve copy space by shifting a following binary suffix

The source is bracketed by two marks; arbitrary workspace may precede the
left mark. A binary suffix follows the right mark and ends at the tape's
implicit blank area. This fixed 27-state machine creates `source.length + 1`
blank cells between the right mark and that suffix, restores the source, and
returns to its first cell. No scratch-size counter or preallocated blank block
is required. The suffix is shifted, with all its bits preserved in order.

The shifting phase uses the same carried-symbol idea as the historical
blank-terminated ripple insertion. Here its exact execution is proved for the
new machine's control states, including return to the insertion cursor.
The binary-suffix condition matters: internal blanks would terminate a shift.
Installing the two source marks remains a separate boundary operation.
-/

namespace PNP.TM.ReserveCopySpace

open PNP.Strings SegmentScan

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
    | 0, .zero => ⟨.running 1, .blank, .right⟩
    | 0, .one => ⟨.running 2, .blank, .right⟩
    | 0, .mark => ⟨.running 21, .mark, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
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
    | 19, .zero | 19, .one => ⟨.running 19, s, .left⟩
    | 20, .zero | 20, .one => ⟨.running 20, s, .left⟩
    | 19, .blank => ⟨.running 0, .zero, .right⟩
    | 20, .blank => ⟨.running 0, .one, .right⟩
    | 21, .blank => ⟨.running 21, .blank, .right⟩
    | 21, .mark => ⟨.running 22, .blank, .left⟩
    | 22, .blank => ⟨.running 22, .blank, .left⟩
    | 22, .mark => ⟨.running 23, .mark, .left⟩
    | 23, .zero | 23, .one => ⟨.running 23, s, .left⟩
    | 23, .mark => ⟨.halted .accept, .mark, .right⟩
    | 24, .zero | 24, .one => ⟨.running 24, s, .right⟩
    | 24, .mark => ⟨.running 11, .mark, .right⟩
    | 25, .mark => ⟨.running 26, .mark, .left⟩
    | 26, .zero | 26, .one => ⟨.running 26, s, .left⟩
    | 26, .mark => ⟨.running 0, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def inputTape (source suffix : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame) (source.map bitToSymbol ++ .mark :: suffix.map bitToSymbol)

def layout (pre rest suffix : BitString) (gap : Nat) (leftFrame : List Symbol) : Tape :=
  fromRight ((pre.map bitToSymbol).reverse ++ .mark :: leftFrame)
    (rest.map bitToSymbol ++ .mark :: (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol))

def reservedTape (source suffix : BitString) (gap : Nat) (leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame)
    (source.map bitToSymbol ++ .mark :: (List.replicate (gap + 1) .blank ++ suffix.map bitToSymbol))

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
theorem setup_cursor (source suffix : BitString) (leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, inputTape source suffix leftFrame⟩
      (2 * source.length + 2 * suffix.length + 5) =
      ⟨.running 0, layout [] source suffix 0 leftFrame⟩ := by
  have hscan := scan_bits_right 24 source (.mark :: leftFrame) (.mark :: suffix.map bitToSymbol)
    (by intro b; cases b <;> rfl)
  have hsep := step_right machine 24 .mark .mark (.running (carryState none none))
    ((source.map bitToSymbol).reverse ++ .mark :: leftFrame) (suffix.map bitToSymbol) rfl
  have hinsert := insert_mark none suffix (.mark :: ((source.map bitToSymbol).reverse ++ .mark :: leftFrame))
  have hbackSep := step_fromLeft machine 25 .mark .mark (.running 26)
    ((source.map bitToSymbol).reverse ++ .mark :: leftFrame) (.mark :: suffix.map bitToSymbol) rfl
  have hback := scan_bits_left 26 source (.mark :: leftFrame) (.mark :: .mark :: suffix.map bitToSymbol)
    (by intro b; cases b <;> rfl)
  have hhome := step_right machine 26 .mark .mark (.running 0) leftFrame
    (source.map bitToSymbol ++ .mark :: .mark :: suffix.map bitToSymbol) rfl
  have ht := chain (chain (chain (chain (chain hscan (k := 1) hsep) hinsert)
    (k := 1) hbackSep) hback) (k := 1) hhome
  have htime : source.length + 1 + (2 * suffix.length + 2) + 1 + source.length + 1 =
      2 * source.length + 2 * suffix.length + 5 := by omega
  rw [htime] at ht
  exact ht

/-- One source bit creates one new blank before the moving cursor. All
    following bits are shifted right, and the temporary source hole is restored. -/
theorem reserve_bit (pre rest suffix : BitString) (b : Bool) (gap : Nat)
    (leftFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre (b :: rest) suffix gap leftFrame⟩
      (2 * (rest.length + gap + suffix.length) + 8) =
      ⟨.running 0, layout (pre ++ [b]) rest suffix (gap + 1) leftFrame⟩ := by
  let sourceLeft := (pre.map bitToSymbol).reverse ++ .mark :: leftFrame
  let gapLeft := .mark :: ((rest.map bitToSymbol).reverse ++ .blank :: sourceLeft)
  have hstart := step_right machine 0 (bitToSymbol b) .blank (.running (seekSource b)) sourceLeft
    (rest.map bitToSymbol ++ .mark :: (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol))
    (by cases b <;> rfl)
  have hsource := scan_bits_right (seekSource b) rest (.blank :: sourceLeft)
    (.mark :: (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol))
    (by intro a; cases b <;> cases a <;> rfl)
  have hsep := step_right machine (seekSource b) .mark .mark (.running (seekGap b))
    ((rest.map bitToSymbol).reverse ++ .blank :: sourceLeft)
    (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol) (by cases b <;> rfl)
  have hgap := scan_blanks_right (seekGap b) gap gapLeft (.mark :: suffix.map bitToSymbol)
    (by cases b <;> rfl)
  have hcursor := step_right machine (seekGap b) .mark .blank (.running (carryState (some b) none))
    (List.replicate gap .blank ++ gapLeft) (suffix.map bitToSymbol) (by cases b <;> rfl)
  have hinsert := insert_mark (some b) suffix (.blank :: (List.replicate gap .blank ++ gapLeft))
  have hbackGap := scan_blanks_left (returnGap b) (gap + 1) gapLeft (.mark :: suffix.map bitToSymbol)
    (by cases b <;> rfl)
  have hbackSep := step_fromLeft machine (returnGap b) .mark .mark (.running (restoreSource b))
    ((rest.map bitToSymbol).reverse ++ .blank :: sourceLeft)
    (List.replicate (gap + 1) .blank ++ .mark :: suffix.map bitToSymbol) (by cases b <;> rfl)
  have hbackSource := scan_bits_left (restoreSource b) rest (.blank :: sourceLeft)
    (.mark :: (List.replicate (gap + 1) .blank ++ .mark :: suffix.map bitToSymbol))
    (by intro a; cases b <;> cases a <;> rfl)
  have hrestore := step_right machine (restoreSource b) .blank (bitToSymbol b) (.running 0) sourceLeft
    (rest.map bitToSymbol ++ .mark :: (List.replicate (gap + 1) .blank ++ .mark :: suffix.map bitToSymbol))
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
  simpa [layout, sourceLeft, List.map_append, List.reverse_append, List.append_assoc] using ht

theorem reserve_to_end (pre rest suffix : BitString) (gap : Nat) (leftFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre rest suffix gap leftFrame⟩
      (rest.length * (2 * (rest.length + gap + suffix.length) + 6)) =
      ⟨.running 0, layout (pre ++ rest) [] suffix (gap + rest.length) leftFrame⟩ := by
  induction rest generalizing pre gap with
  | nil => simp
  | cons b rest ih =>
      have ht := chain (reserve_bit pre rest suffix b gap leftFrame) (ih (pre ++ [b]) (gap + 1))
      have htime : 2 * (rest.length + gap + suffix.length) + 8 +
          rest.length * (2 * (rest.length + (gap + 1) + suffix.length) + 6) =
          (b :: rest).length * (2 * ((b :: rest).length + gap + suffix.length) + 6) := by
        simp [Nat.add_mul, Nat.mul_add]
        omega
      rw [htime] at ht
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

/-- Turn the moving cursor into the spare terminating blank and return to
    the source start, preserving the complete newly created scratch region. -/
theorem finish (source suffix : BitString) (gap : Nat) (leftFrame : List Symbol) :
    steps machine ⟨.running 0, layout source [] suffix gap leftFrame⟩
      (2 * gap + source.length + 4) =
      ⟨.halted .accept, reservedTape source suffix gap leftFrame⟩ := by
  let sourceLeft := (source.map bitToSymbol).reverse ++ .mark :: leftFrame
  have hsep := step_right machine 0 .mark .mark (.running 21) sourceLeft
    (List.replicate gap .blank ++ .mark :: suffix.map bitToSymbol) rfl
  have hgap := scan_blanks_right 21 gap (.mark :: sourceLeft) (.mark :: suffix.map bitToSymbol) rfl
  have hcursor := step_left machine 21 .mark .blank (.running 22)
    (List.replicate gap .blank ++ .mark :: sourceLeft) (suffix.map bitToSymbol) rfl
  have hbackGap := scan_blanks_left 22 gap (.mark :: sourceLeft) (.blank :: suffix.map bitToSymbol) rfl
  have hbackSep := step_fromLeft machine 22 .mark .mark (.running 23) sourceLeft
    (List.replicate gap .blank ++ .blank :: suffix.map bitToSymbol) rfl
  have hbackSource := scan_bits_left 23 source (.mark :: leftFrame)
    (.mark :: (List.replicate gap .blank ++ .blank :: suffix.map bitToSymbol))
    (by intro b; cases b <;> rfl)
  have hhome := step_right machine 23 .mark .mark (.halted .accept) leftFrame
    (source.map bitToSymbol ++ .mark :: (List.replicate gap .blank ++ .blank :: suffix.map bitToSymbol)) rfl
  have ht := chain (chain (chain (chain (chain (chain (j := 1) hsep hgap) (k := 1) hcursor)
    hbackGap) (k := 1) hbackSep) hbackSource) (k := 1) hhome
  have htime : 1 + gap + 1 + gap + 1 + source.length + 1 = 2 * gap + source.length + 4 := by omega
  rw [htime] at ht
  simpa [layout, reservedTape, sourceLeft, List.replicate_succ', List.append_assoc] using ht

def reserveTime (sourceSize suffixSize : Nat) : Nat :=
  sourceSize * (2 * (sourceSize + suffixSize) + 6) + 5 * sourceSize + 2 * suffixSize + 9

/-- Exact allocation into the tape's unbounded blank area, with the binary
    suffix shifted intact. The output is the copier's actual required entry. -/
theorem reserve_exact (source suffix : BitString) (leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, inputTape source suffix leftFrame⟩
      (reserveTime source.length suffix.length) =
      ⟨.halted .accept, BinaryCopy.layout [] source 1 (.mark :: leftFrame) (suffix.map bitToSymbol)⟩ := by
  have hloop := reserve_to_end [] source suffix 0 leftFrame
  simp only [List.nil_append, Nat.zero_add, Nat.add_zero] at hloop
  have ht := chain (chain (setup_cursor source suffix leftFrame) hloop)
    (finish source suffix source.length leftFrame)
  have htime : 2 * source.length + 2 * suffix.length + 5 +
      source.length * (2 * (source.length + suffix.length) + 6) + (2 * source.length + source.length + 4) =
      reserveTime source.length suffix.length := by unfold reserveTime; omega
  rw [htime] at ht
  exact ht

/-- The same input with an explicitly stored trailing blank. This is the
    representation produced by the state-bound constructor. -/
def explicitInputTape (source suffix : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame)
    (source.map bitToSymbol ++ .mark :: (suffix.map bitToSymbol ++ [.blank]))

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

theorem setup_cursor_explicit (source suffix : BitString) (leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, explicitInputTape source suffix leftFrame⟩
      (2 * source.length + 2 * suffix.length + 5) =
      ⟨.running 0, layout [] source suffix 0 leftFrame⟩ := by
  have hscan := scan_bits_right 24 source (.mark :: leftFrame)
    (.mark :: (suffix.map bitToSymbol ++ [.blank])) (by intro b; cases b <;> rfl)
  have hsep := step_right machine 24 .mark .mark (.running (carryState none none))
    ((source.map bitToSymbol).reverse ++ .mark :: leftFrame) (suffix.map bitToSymbol ++ [.blank]) rfl
  have hinsert := insert_mark_explicit none suffix (.mark :: ((source.map bitToSymbol).reverse ++ .mark :: leftFrame))
  have hbackSep := step_fromLeft machine 25 .mark .mark (.running 26)
    ((source.map bitToSymbol).reverse ++ .mark :: leftFrame) (.mark :: suffix.map bitToSymbol) rfl
  have hback := scan_bits_left 26 source (.mark :: leftFrame) (.mark :: .mark :: suffix.map bitToSymbol)
    (by intro b; cases b <;> rfl)
  have hhome := step_right machine 26 .mark .mark (.running 0) leftFrame
    (source.map bitToSymbol ++ .mark :: .mark :: suffix.map bitToSymbol) rfl
  have ht := chain (chain (chain (chain (chain hscan (k := 1) hsep) hinsert)
    (k := 1) hbackSep) hback) (k := 1) hhome
  have htime : source.length + 1 + (2 * suffix.length + 2) + 1 + source.length + 1 =
      2 * source.length + 2 * suffix.length + 5 := by omega
  rwa [htime] at ht

/-- The first insertion consumes the explicit blank; the final output agrees
    exactly with the existing allocation contract, including suffix shape. -/
theorem reserve_exact_explicit (source suffix : BitString) (leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, explicitInputTape source suffix leftFrame⟩
      (reserveTime source.length suffix.length) =
      ⟨.halted .accept, BinaryCopy.layout [] source 1 (.mark :: leftFrame) (suffix.map bitToSymbol)⟩ := by
  have hloop := reserve_to_end [] source suffix 0 leftFrame
  simp only [List.nil_append, Nat.zero_add, Nat.add_zero] at hloop
  have ht := chain (chain (setup_cursor_explicit source suffix leftFrame) hloop)
    (finish source suffix source.length leftFrame)
  have htime : 2 * source.length + 2 * suffix.length + 5 +
      source.length * (2 * (source.length + suffix.length) + 6) + (2 * source.length + source.length + 4) =
      reserveTime source.length suffix.length := by unfold reserveTime; omega
  rwa [htime] at ht

/-- Allocation and copying in a single fixed machine. -/
def copyMachine : TM 36 := seq machine BinaryCopy.machine

theorem reserve_copy_run (source suffix : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ reserveTime source.length suffix.length + source.length * (2 * source.length + 3) + 1 ∧
      steps copyMachine ⟨.running copyMachine.start, inputTape source suffix leftFrame⟩ k =
        ⟨.halted .accept, BinaryCopy.copiedTape source 1 (.mark :: leftFrame) (suffix.map bitToSymbol)⟩ := by
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs machine BinaryCopy.machine (inputTape source suffix leftFrame)
    (BinaryCopy.layout [] source 1 (.mark :: leftFrame) (suffix.map bitToSymbol))
    (BinaryCopy.copiedTape source 1 (.mark :: leftFrame) (suffix.map bitToSymbol))
    (reserveTime source.length suffix.length) (source.length * (2 * source.length + 3) + 1) .accept
    (reserve_exact source suffix leftFrame)
    (BinaryCopy.copy_exact source 1 (.mark :: leftFrame) (suffix.map bitToSymbol))
  exact ⟨k, by omega, ht⟩

/-- Compose the explicit-blank entry with the same copier. -/
theorem reserve_copy_run_explicit (source suffix : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ reserveTime source.length suffix.length + source.length * (2 * source.length + 3) + 1 ∧
      steps copyMachine ⟨.running copyMachine.start, explicitInputTape source suffix leftFrame⟩ k =
        ⟨.halted .accept, BinaryCopy.copiedTape source 1 (.mark :: leftFrame) (suffix.map bitToSymbol)⟩ := by
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs machine BinaryCopy.machine (explicitInputTape source suffix leftFrame)
    (BinaryCopy.layout [] source 1 (.mark :: leftFrame) (suffix.map bitToSymbol))
    (BinaryCopy.copiedTape source 1 (.mark :: leftFrame) (suffix.map bitToSymbol))
    (reserveTime source.length suffix.length) (source.length * (2 * source.length + 3) + 1) .accept
    (reserve_exact_explicit source suffix leftFrame)
    (BinaryCopy.copy_exact source 1 (.mark :: leftFrame) (suffix.map bitToSymbol))
  exact ⟨k, by omega, ht⟩

theorem reserve_copy_time_bound (n s : Nat) :
    reserveTime n s + n * (2 * n + 3) + 1 ≤ 4 * (n + s + 3) * (n + s + 3) := by
  let size := n + s
  have hn : n ≤ size := by omega
  have hr := Nat.mul_le_mul_right (2 * size + 6) hn
  have hc := Nat.mul_le_mul hn (show 2 * n + 3 ≤ 2 * size + 3 by omega)
  calc
    _ ≤ size * (2 * size + 6) + 5 * size + 9 + size * (2 * size + 3) + 1 := by
      unfold reserveTime
      change n * (2 * size + 6) + 5 * n + 2 * s + 9 + n * (2 * n + 3) + 1 ≤ _
      omega
    _ ≤ 4 * (size + 3) * (size + 3) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm size 2]
      omega

/-- An explicit machine copies a marked source with an adjacent binary suffix,
    including the cost of creating its scratch region from unused tape cells. -/
theorem reserve_copy_quadratic (source suffix : BitString) (leftFrame : List Symbol) :
    ∃ k tape, k ≤ 4 * (source.length + suffix.length + 3) * (source.length + suffix.length + 3) ∧
      steps copyMachine ⟨.running copyMachine.start, inputTape source suffix leftFrame⟩ k =
        ⟨.halted .accept, tape⟩ ∧
      tape.left = .mark :: ((source.map bitToSymbol).reverse ++ .mark :: leftFrame) ∧
      tape.head :: tape.right = source.map bitToSymbol ++ .blank :: suffix.map bitToSymbol := by
  obtain ⟨k, hk, ht⟩ := reserve_copy_run source suffix leftFrame
  exact ⟨k, _, Nat.le_trans hk (reserve_copy_time_bound _ _), ht,
    BinaryCopy.copiedTape_source source 1 (.mark :: leftFrame) (suffix.map bitToSymbol),
    by simpa using BinaryCopy.copiedTape_contents source 0 (.mark :: leftFrame) (suffix.map bitToSymbol)⟩

end PNP.TM.ReserveCopySpace
