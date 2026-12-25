import PNP.TM.SegmentScan
import PNP.TM.Transducer

/-!
# Source-preserving binary copying on a framed scratch region

The nine-state machine copies a binary word to the right of a separating mark.
It temporarily replaces the current source bit by a blank, carries the bit in
finite control, appends it to the destination, then restores the source bit.
The head advances through the source until it reaches the separating mark.
The accepting exit moves right to the first copied bit (or the output blank).

The initial destination has at least `word.length + 1` reserved blank cells.
Arbitrary workspace can follow those cells or precede the source. Allocating
that scratch region and locating the source are separate obligations. This
machine handles actual binary words, including the existing unary encodings;
it does not copy structural blank/mark symbols as data.
-/

namespace PNP.TM.BinaryCopy

open PNP.Strings SegmentScan

def sourceState (b : Bool) : Fin 9 := if b then 2 else 1
def destinationState (b : Bool) : Fin 9 := if b then 4 else 3
def returnCopyState (b : Bool) : Fin 9 := if b then 6 else 5
def returnSourceState (b : Bool) : Fin 9 := if b then 8 else 7

def machine : TM 9 where
  start := 0
  transition := fun q s =>
    match q.val, s with
    | 0, .zero => ⟨.running 1, .blank, .right⟩
    | 0, .one => ⟨.running 2, .blank, .right⟩
    | 0, .mark => ⟨.halted .accept, .mark, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 1, .mark => ⟨.running 3, .mark, .right⟩
    | 2, .mark => ⟨.running 4, .mark, .right⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .right⟩
    | 4, .zero | 4, .one => ⟨.running 4, s, .right⟩
    | 3, .blank => ⟨.running 5, .zero, .left⟩
    | 4, .blank => ⟨.running 6, .one, .left⟩
    | 5, .zero | 5, .one => ⟨.running 5, s, .left⟩
    | 6, .zero | 6, .one => ⟨.running 6, s, .left⟩
    | 5, .mark => ⟨.running 7, .mark, .left⟩
    | 6, .mark => ⟨.running 8, .mark, .left⟩
    | 7, .zero | 7, .one => ⟨.running 7, s, .left⟩
    | 8, .zero | 8, .one => ⟨.running 8, s, .left⟩
    | 7, .blank => ⟨.running 0, .zero, .right⟩
    | 8, .blank => ⟨.running 0, .one, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

/-- `pre` has already been copied; `rest` has not. The source is `pre ++ rest`.
    `spare` is the blank capacity left after the complete copy. -/
def layout (pre rest : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight ((pre.map bitToSymbol).reverse ++ leftFrame)
    (rest.map bitToSymbol ++ .mark ::
      (pre.map bitToSymbol ++ List.replicate (rest.length + spare) .blank ++ rightFrame))

def copiedTape (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight (.mark :: ((word.map bitToSymbol).reverse ++ leftFrame))
    (word.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame)

/-- The complete original word remains immediately behind the output anchor. -/
theorem copiedTape_source (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    (copiedTape word spare leftFrame rightFrame).left =
      .mark :: ((word.map bitToSymbol).reverse ++ leftFrame) := by
  cases word <;> cases spare <;> cases rightFrame <;> rfl

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem scan_bits_right (q : Fin 9) (word : BitString) (left rest : List Symbol)
    (hq : ∀ b, machine.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .right⟩) :
    steps machine ⟨.running q, fromRight left (word.map bitToSymbol ++ rest)⟩ word.length =
      ⟨.running q, fromRight ((word.map bitToSymbol).reverse ++ left) rest⟩ := by
  simpa using scan_right machine q id (word.map bitToSymbol) left rest (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs
    exact hq b)

private theorem scan_bits_left (q : Fin 9) (word : BitString) (left rest : List Symbol)
    (hq : ∀ b, machine.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .left⟩) :
    steps machine ⟨.running q, fromLeft ((word.map bitToSymbol).reverse ++ left) rest⟩ word.length =
      ⟨.running q, fromLeft left (word.map bitToSymbol ++ rest)⟩ := by
  simpa using scan_left machine q id (word.map bitToSymbol).reverse left rest (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    exact hq b)

/-- One shuttle copies and restores one source bit. Its cost includes both
    scans of the remaining source and both scans of the copied prefix. -/
theorem copy_bit (pre rest : BitString) (b : Bool) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre (b :: rest) spare leftFrame rightFrame⟩
      (2 * (pre.length + rest.length) + 5) =
      ⟨.running 0, layout (pre ++ [b]) rest spare leftFrame rightFrame⟩ := by
  let sourceLeft := (pre.map bitToSymbol).reverse ++ leftFrame
  let tail := List.replicate (rest.length + spare) Symbol.blank ++ rightFrame
  have hstart := step_right machine 0 (bitToSymbol b) .blank (.running (sourceState b)) sourceLeft
    (rest.map bitToSymbol ++ .mark :: (pre.map bitToSymbol ++ .blank :: tail)) (by cases b <;> rfl)
  have hsource := scan_bits_right (sourceState b) rest (.blank :: sourceLeft)
    (.mark :: (pre.map bitToSymbol ++ .blank :: tail)) (by intro a; cases b <;> cases a <;> rfl)
  have hsep := step_right machine (sourceState b) .mark .mark (.running (destinationState b))
    ((rest.map bitToSymbol).reverse ++ .blank :: sourceLeft)
    (pre.map bitToSymbol ++ .blank :: tail) (by cases b <;> rfl)
  have hdest := scan_bits_right (destinationState b) pre
    (.mark :: ((rest.map bitToSymbol).reverse ++ .blank :: sourceLeft)) (.blank :: tail)
    (by intro a; cases b <;> cases a <;> rfl)
  have hwrite := step_left machine (destinationState b) .blank (bitToSymbol b)
    (.running (returnCopyState b))
    ((pre.map bitToSymbol).reverse ++ .mark :: ((rest.map bitToSymbol).reverse ++ .blank :: sourceLeft))
    tail (by cases b <;> rfl)
  have hbackCopy := scan_bits_left (returnCopyState b) pre
    (.mark :: ((rest.map bitToSymbol).reverse ++ .blank :: sourceLeft)) (bitToSymbol b :: tail)
    (by intro a; cases b <;> cases a <;> rfl)
  have hbackSep := step_fromLeft machine (returnCopyState b) .mark .mark
    (.running (returnSourceState b)) ((rest.map bitToSymbol).reverse ++ .blank :: sourceLeft)
    (pre.map bitToSymbol ++ bitToSymbol b :: tail) (by cases b <;> rfl)
  have hbackSource := scan_bits_left (returnSourceState b) rest (.blank :: sourceLeft)
    (.mark :: (pre.map bitToSymbol ++ bitToSymbol b :: tail))
    (by intro a; cases b <;> cases a <;> rfl)
  have hrestore := step_right machine (returnSourceState b) .blank (bitToSymbol b) (.running 0)
    sourceLeft (rest.map bitToSymbol ++ .mark :: (pre.map bitToSymbol ++ bitToSymbol b :: tail))
    (by cases b <;> rfl)
  have htoSep := chain (chain (j := 1) hstart hsource) (k := 1) hsep
  have htoDest := chain (chain htoSep hdest) (k := 1) hwrite
  have htoSource := chain (chain htoDest hbackCopy) (k := 1) hbackSep
  have ht := chain (chain htoSource hbackSource) (k := 1) hrestore
  have htime : 1 + rest.length + 1 + pre.length + 1 + pre.length + 1 + rest.length + 1 =
      2 * (pre.length + rest.length) + 5 := by omega
  rw [htime] at ht
  simpa [layout, sourceLeft, tail, List.length_cons, Nat.add_right_comm,
    List.replicate_succ, List.map_append, List.reverse_append, List.append_assoc] using ht

/-- Exact execution to the separating mark, before the final accepting step. -/
theorem copy_to_separator (pre rest : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre rest spare leftFrame rightFrame⟩
      (rest.length * (2 * (pre.length + rest.length) + 3)) =
      ⟨.running 0, layout (pre ++ rest) [] spare leftFrame rightFrame⟩ := by
  induction rest generalizing pre with
  | nil => simp [layout]
  | cons b rest ih =>
      have ht := chain (copy_bit pre rest b spare leftFrame rightFrame) (ih (pre ++ [b]))
      have htime : 2 * (pre.length + rest.length) + 5 +
          rest.length * (2 * ((pre ++ [b]).length + rest.length) + 3) =
          (b :: rest).length * (2 * (pre.length + (b :: rest).length) + 3) := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        simp [Nat.add_mul, Nat.mul_add]
        omega
      rw [htime] at ht
      simpa [List.append_assoc] using ht

theorem copy_exact (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout [] word spare leftFrame rightFrame⟩
      (word.length * (2 * word.length + 3) + 1) =
      ⟨.halted .accept, copiedTape word spare leftFrame rightFrame⟩ := by
  have ht := copy_to_separator [] word spare leftFrame rightFrame
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at ht
  have hfinish := step_right machine 0 .mark .mark (.halted .accept)
    ((word.map bitToSymbol).reverse ++ leftFrame)
    (word.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame) rfl
  have hfinish' : steps machine ⟨.running 0, layout word [] spare leftFrame rightFrame⟩ 1 =
      ⟨.halted .accept, copiedTape word spare leftFrame rightFrame⟩ := by
    simpa [layout, copiedTape] using hfinish
  exact chain ht hfinish'

/-- With a reserved terminating blank, the output reader recovers precisely
    the copied word and ignores all following workspace. -/
theorem copiedTape_contents (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    (copiedTape word (spare + 1) leftFrame rightFrame).head ::
      (copiedTape word (spare + 1) leftFrame rightFrame).right =
      word.map bitToSymbol ++ .blank :: (List.replicate spare .blank ++ rightFrame) := by
  cases word <;> simp [copiedTape, fromRight, List.replicate_succ]

theorem copiedTape_output (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    readOutput (copiedTape word (spare + 1) leftFrame rightFrame) = some word := by
  change readBits _ = some word
  rw [copiedTape_contents, readBits_map_blank]

end PNP.TM.BinaryCopy
