import PNP.TM.FramedOutput

/-!
# Append a tape-stored unary register to a binary output

This fixed seven-state machine copies each register one by making a temporary
blank hole, shuttling to the output, and restoring the source cell on return.
The loop length is controlled by the source delimiter, never by an
input-dependent number of machine states. The accepting exit restores the
left register mark. The source, existing output, and exterior frames survive.
-/

namespace PNP.TM.UnaryAppend

open PNP.Strings SegmentScan FramedOutput

def machine : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 2, .blank, .right⟩
    | 1, .mark => ⟨.running 6, .mark, .left⟩
    | 2, .one => ⟨.running 2, .one, .right⟩
    | 2, .mark => ⟨.running 3, .mark, .right⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .right⟩
    | 3, .blank => ⟨.running 4, .one, .left⟩
    | 4, .zero | 4, .one => ⟨.running 4, s, .left⟩
    | 4, .mark => ⟨.running 5, .mark, .left⟩
    | 5, .one => ⟨.running 5, .one, .left⟩
    | 5, .blank => ⟨.running 1, .one, .right⟩
    | 6, .one => ⟨.running 6, .one, .left⟩
    | 6, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

/-- `used` source ones are behind the cursor; `count` are still to be copied.
    `word` is the whole current output, including all previously copied ones. -/
def cursorTape (used count : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight (List.replicate used .one ++ .mark :: leftFrame)
    (List.replicate count .one ++ .mark ::
      (word.map bitToSymbol ++ List.replicate (count + spare) .blank ++ rightFrame))

theorem copy_one (used remaining : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 1, cursorTape used (remaining + 1) word spare leftFrame rightFrame⟩
      (2 * (remaining + word.length) + 5) =
      ⟨.running 1, cursorTape (used + 1) remaining (word ++ [true]) spare leftFrame rightFrame⟩ := by
  let sourceLeft := List.replicate used Symbol.one ++ .mark :: leftFrame
  let source := List.replicate remaining Symbol.one
  let tail := List.replicate (remaining + spare) Symbol.blank ++ rightFrame
  have hstart := step_right machine 1 .one .blank (.running 2) sourceLeft
    (source ++ .mark :: (word.map bitToSymbol ++ .blank :: tail)) rfl
  have hsource := scan_right machine 2 id source (.blank :: sourceLeft)
    (.mark :: (word.map bitToSymbol ++ .blank :: tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [source, List.map_id, List.reverse_replicate, List.length_replicate] at hsource
  have hsep := step_right machine 2 .mark .mark (.running 3)
    (source ++ .blank :: sourceLeft) (word.map bitToSymbol ++ .blank :: tail) rfl
  have hdest := scan_bits_right machine 3 word (.mark :: (source ++ .blank :: sourceLeft))
    (.blank :: tail) (by intro a; cases a <;> rfl)
  have hwrite := step_left machine 3 .blank .one (.running 4)
    ((word.map bitToSymbol).reverse ++ .mark :: (source ++ .blank :: sourceLeft)) tail rfl
  have hback := scan_bits_left machine 4 word (.mark :: (source ++ .blank :: sourceLeft))
    (.one :: tail) (by intro a; cases a <;> rfl)
  have hbackSep := step_fromLeft machine 4 .mark .mark (.running 5)
    (source ++ .blank :: sourceLeft) (word.map bitToSymbol ++ .one :: tail) rfl
  have hbackSource := scan_left machine 5 id source (.blank :: sourceLeft)
    (.mark :: (word.map bitToSymbol ++ .one :: tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [source, List.map_id, List.reverse_replicate, List.length_replicate] at hbackSource
  have hrestore := step_right machine 5 .blank .one (.running 1) sourceLeft
    (source ++ .mark :: (word.map bitToSymbol ++ .one :: tail)) rfl
  have hfirst := chain (chain (j := 1) hstart hsource) (k := 1) hsep
  have hnext := chain (chain hfirst hdest) (k := 1) hwrite
  have hreturn := chain (chain hnext hback) (k := 1) hbackSep
  have ht := chain (chain hreturn hbackSource) (k := 1) hrestore
  have htime : 1 + remaining + 1 + word.length + 1 + word.length + 1 + remaining + 1 =
      2 * (remaining + word.length) + 5 := by omega
  rw [htime] at ht
  simpa [cursorTape, sourceLeft, source, tail, List.replicate_succ,
    Nat.add_right_comm, List.map_append, bitToSymbol, List.append_assoc] using ht

/-- Exact execution of the tape-controlled loop to its source delimiter. -/
theorem copy_loop (used count : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 1, cursorTape used count word spare leftFrame rightFrame⟩
      (count * (2 * (count + word.length) + 3)) =
      ⟨.running 1, cursorTape (used + count) 0
        (word ++ List.replicate count true) spare leftFrame rightFrame⟩ := by
  induction count generalizing used word with
  | zero => simp
  | succ count ih =>
      have ht := chain (copy_one used count word spare leftFrame rightFrame)
        (ih (used + 1) (word ++ [true]))
      have htime : 2 * (count + word.length) + 5 +
          count * (2 * (count + (word ++ [true]).length) + 3) =
          (count + 1) * (2 * (count + 1 + word.length) + 3) := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        simp [Nat.add_mul, Nat.mul_add]
        omega
      rw [htime] at ht
      simpa [List.replicate_succ, List.append_assoc, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using ht

theorem rewind (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 1, cursorTape index 0 word spare leftFrame rightFrame⟩
      (index + 2) =
      ⟨.halted .accept, layout index word spare leftFrame rightFrame⟩ := by
  let source := List.replicate index Symbol.one
  let tail := word.map bitToSymbol ++ List.replicate spare Symbol.blank ++ rightFrame
  have hstart := step_left machine 1 .mark .mark (.running 6)
    (source ++ .mark :: leftFrame) tail rfl
  have hsource := scan_left machine 6 id source (.mark :: leftFrame) (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [source, List.map_id, List.reverse_replicate, List.length_replicate] at hsource
  have hhalt : steps machine
      ⟨.running 6, fromLeft (.mark :: leftFrame) (source ++ .mark :: tail)⟩ 1 =
      ⟨.halted .accept, layout index word spare leftFrame rightFrame⟩ := rfl
  have ht := chain (chain (j := 1) hstart hsource) hhalt
  have htime : 1 + index + 1 = index + 2 := by omega
  rw [htime] at ht
  simpa [cursorTape, source, tail] using ht

/-- Copy an arbitrary tape-stored index, then restore the initial cursor.
    Exactly `index` blank cells are consumed; a zero index is handled too. -/
theorem run (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout index word (index + spare) leftFrame rightFrame⟩
      (index * (2 * (index + word.length) + 4) + 3) =
      ⟨.halted .accept, layout index (word ++ List.replicate index true) spare leftFrame rightFrame⟩ := by
  have hstart : steps machine
      ⟨.running machine.start, layout index word (index + spare) leftFrame rightFrame⟩ 1 =
      ⟨.running 1, cursorTape 0 index word spare leftFrame rightFrame⟩ := by
    change steps machine ⟨.running 0, _⟩ 1 = _
    have hs := step_right machine 0 .mark .mark (.running 1) leftFrame
      (List.replicate index .one ++ .mark ::
        (word.map bitToSymbol ++ List.replicate (index + spare) .blank ++ rightFrame)) rfl
    simpa [layout, cursorTape, List.append_assoc] using hs
  have hloop := copy_loop 0 index word spare leftFrame rightFrame
  simp only [Nat.zero_add] at hloop
  have ht := chain (chain hstart hloop)
    (rewind index (word ++ List.replicate index true) spare leftFrame rightFrame)
  have htime : 1 + index * (2 * (index + word.length) + 3) + (index + 2) =
      index * (2 * (index + word.length) + 4) + 3 := by
    simp only [Nat.mul_add]
    omega
  rwa [htime] at ht

end PNP.TM.UnaryAppend
