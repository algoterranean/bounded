import PNP.TM.BinaryCopy

/-!
# Reverse a binary word while preserving the source

The eleven-state machine walks the source from right to left, appending each
bit to the destination and restoring the temporary source hole. The source
is bracketed by marks; the destination has reserved capacity. The exact exit
places the head on the reversed copy. Allocation is a separate operation.
-/

namespace PNP.TM.BinaryReverseCopy

open PNP.Strings SegmentScan

def sourceState (b : Bool) : Fin 11 := if b then 2 else 1
def destinationState (b : Bool) : Fin 11 := if b then 4 else 3
def returnCopyState (b : Bool) : Fin 11 := if b then 6 else 5
def returnSourceState (b : Bool) : Fin 11 := if b then 8 else 7

def machine : TM 11 where
  start := 9
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .blank, .right⟩
    | 0, .one => ⟨.running 2, .blank, .right⟩
    | 0, .mark => ⟨.running 10, .mark, .right⟩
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
    | 7, .blank => ⟨.running 0, .zero, .left⟩
    | 8, .blank => ⟨.running 0, .one, .left⟩
    | 9, .zero | 9, .one => ⟨.running 9, s, .right⟩
    | 9, .mark => ⟨.running 0, .mark, .left⟩
    | 10, .zero | 10, .one => ⟨.running 10, s, .right⟩
    | 10, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

/-- `pre` is the copy so far; `rest` is unread source in right-to-left order. -/
def layout (pre rest : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) : Tape :=
  fromLeft (rest.map bitToSymbol ++ .mark :: leftFrame)
    ((pre.map bitToSymbol).reverse ++ .mark ::
      (pre.map bitToSymbol ++ List.replicate (rest.length + spare) .blank ++ rightFrame))

def copiedTape (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight (.mark :: ((word.map bitToSymbol).reverse ++ .mark :: leftFrame))
    (word.reverse.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame)

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem scan_bits_right (q : Fin 11) (word : BitString) (left rest : List Symbol)
    (hq : ∀ b, machine.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .right⟩) :
    steps machine ⟨.running q, fromRight left (word.map bitToSymbol ++ rest)⟩ word.length =
      ⟨.running q, fromRight ((word.map bitToSymbol).reverse ++ left) rest⟩ := by
  simpa using scan_right machine q id (word.map bitToSymbol) left rest (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; exact hq b)

private theorem scan_bits_left (q : Fin 11) (word : BitString) (left rest : List Symbol)
    (hq : ∀ b, machine.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .left⟩) :
    steps machine ⟨.running q, fromLeft ((word.map bitToSymbol).reverse ++ left) rest⟩ word.length =
      ⟨.running q, fromLeft left (word.map bitToSymbol ++ rest)⟩ := by
  simpa using scan_left machine q id (word.map bitToSymbol).reverse left rest (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); exact hq b)

theorem copy_bit (pre rest : BitString) (b : Bool) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre (b :: rest) spare leftFrame rightFrame⟩
      (4 * pre.length + 5) =
      ⟨.running 0, layout (pre ++ [b]) rest spare leftFrame rightFrame⟩ := by
  let sourceLeft := rest.map bitToSymbol ++ .mark :: leftFrame
  let tail := List.replicate (rest.length + spare) Symbol.blank ++ rightFrame
  have hstart := step_right machine 0 (bitToSymbol b) .blank (.running (sourceState b)) sourceLeft
    ((pre.map bitToSymbol).reverse ++ .mark :: (pre.map bitToSymbol ++ .blank :: tail)) (by cases b <;> rfl)
  have hsource := scan_bits_right (sourceState b) pre.reverse (.blank :: sourceLeft)
    (.mark :: (pre.map bitToSymbol ++ .blank :: tail)) (by intro a; cases b <;> cases a <;> rfl)
  simp only [List.map_reverse, List.reverse_reverse, List.length_reverse] at hsource
  have hsep := step_right machine (sourceState b) .mark .mark (.running (destinationState b))
    (pre.map bitToSymbol ++ .blank :: sourceLeft) (pre.map bitToSymbol ++ .blank :: tail) (by cases b <;> rfl)
  have hdest := scan_bits_right (destinationState b) pre
    (.mark :: (pre.map bitToSymbol ++ .blank :: sourceLeft)) (.blank :: tail) (by intro a; cases b <;> cases a <;> rfl)
  have hw := step_left machine (destinationState b) .blank (bitToSymbol b) (.running (returnCopyState b))
    ((pre.map bitToSymbol).reverse ++ .mark :: (pre.map bitToSymbol ++ .blank :: sourceLeft)) tail (by cases b <;> rfl)
  have hback := scan_bits_left (returnCopyState b) pre (.mark :: (pre.map bitToSymbol ++ .blank :: sourceLeft))
    (bitToSymbol b :: tail) (by intro a; cases b <;> cases a <;> rfl)
  have hs := step_fromLeft machine (returnCopyState b) .mark .mark (.running (returnSourceState b))
    (pre.map bitToSymbol ++ .blank :: sourceLeft) (pre.map bitToSymbol ++ bitToSymbol b :: tail) (by cases b <;> rfl)
  have hr := scan_bits_left (returnSourceState b) pre.reverse (.blank :: sourceLeft)
    (.mark :: (pre.map bitToSymbol ++ bitToSymbol b :: tail)) (by intro a; cases b <;> cases a <;> rfl)
  simp only [List.map_reverse, List.reverse_reverse, List.length_reverse] at hr
  have hh := step_left machine (returnSourceState b) .blank (bitToSymbol b) (.running 0) sourceLeft
    ((pre.map bitToSymbol).reverse ++ .mark :: (pre.map bitToSymbol ++ bitToSymbol b :: tail)) (by cases b <;> rfl)
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (j := 1) hstart hsource)
    (k := 1) hsep) hdest) (k := 1) hw) hback) (k := 1) hs) hr) (k := 1) hh
  have htime : 1 + pre.length + 1 + pre.length + 1 + pre.length + 1 + pre.length + 1 = 4 * pre.length + 5 := by omega
  rw [htime] at ht
  simpa [layout, sourceLeft, tail, List.replicate_succ, List.map_append, List.reverse_append,
    List.append_assoc, fromLeft, Nat.add_right_comm] using ht

theorem copy_to_anchor (pre rest : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre rest spare leftFrame rightFrame⟩
      (rest.length * (4 * pre.length + 2 * rest.length + 3)) =
      ⟨.running 0, layout (pre ++ rest) [] spare leftFrame rightFrame⟩ := by
  induction rest generalizing pre with
  | nil => simp
  | cons b rest ih =>
      have ht := chain (copy_bit pre rest b spare leftFrame rightFrame) (ih (pre ++ [b]))
      have htime : 4 * pre.length + 5 + rest.length * (4 * (pre ++ [b]).length + 2 * rest.length + 3) =
          (b :: rest).length * (4 * pre.length + 2 * (b :: rest).length + 3) := by
        simp [Nat.add_mul, Nat.mul_add]; omega
      rw [htime] at ht
      simpa [List.append_assoc] using ht

theorem copy_exact (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running machine.start, BinaryCopy.layout [] word spare (.mark :: leftFrame) rightFrame⟩
      (word.length * (2 * word.length + 5) + 3) =
      ⟨.halted .accept, copiedTape word spare leftFrame rightFrame⟩ := by
  let tail := List.replicate (word.length + spare) Symbol.blank ++ rightFrame
  have hseek := scan_bits_right 9 word (.mark :: leftFrame) (.mark :: tail) (by intro b; cases b <;> rfl)
  have hturn := step_left machine 9 .mark .mark (.running 0) ((word.map bitToSymbol).reverse ++ .mark :: leftFrame) tail rfl
  have hloop := copy_to_anchor [] word.reverse spare leftFrame rightFrame
  have hhome := step_right machine 0 .mark .mark (.running 10) leftFrame
    ((word.reverse.map bitToSymbol).reverse ++ .mark :: (word.reverse.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame)) rfl
  have hscan := scan_bits_right 10 word (.mark :: leftFrame)
    (.mark :: (word.reverse.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame)) (by intro b; cases b <;> rfl)
  have hend := step_right machine 10 .mark .mark (.halted .accept)
    ((word.map bitToSymbol).reverse ++ .mark :: leftFrame)
    (word.reverse.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame) rfl
  have hfirst : steps machine ⟨.running machine.start, BinaryCopy.layout [] word spare (.mark :: leftFrame) rightFrame⟩
      (word.length + 1) = ⟨.running 0, layout [] word.reverse spare leftFrame rightFrame⟩ := by
    simpa [BinaryCopy.layout, layout, List.map_reverse, tail] using chain hseek (k := 1) hturn
  have hfinal : steps machine ⟨.running 0, layout word.reverse [] spare leftFrame rightFrame⟩
      (1 + word.length + 1) = ⟨.halted .accept, copiedTape word spare leftFrame rightFrame⟩ := by
    have hh := chain (j := 1) hhome (by simpa [List.map_reverse] using hscan)
    have ht := chain hh (k := 1) (by simpa [List.map_reverse, List.append_assoc] using hend)
    simpa [layout, copiedTape, List.map_reverse, List.append_assoc] using ht
  simp only [List.length_nil, List.nil_append, List.length_reverse, Nat.mul_zero, Nat.zero_add] at hloop
  have ht := chain (chain hfirst hloop) hfinal
  have htime : word.length + 1 + word.length * (2 * word.length + 3) + (1 + word.length + 1) =
      word.length * (2 * word.length + 5) + 3 := by simp [Nat.mul_add]; omega
  rwa [htime] at ht

theorem copiedTape_source (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    (copiedTape word spare leftFrame rightFrame).left = .mark :: ((word.map bitToSymbol).reverse ++ .mark :: leftFrame) := by
  unfold copiedTape
  cases word.reverse.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame <;> rfl

end PNP.TM.BinaryReverseCopy
