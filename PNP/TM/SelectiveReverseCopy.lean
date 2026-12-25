import PNP.TM.SparseWord

/-! Reverse-copy the bits of a source containing erased cells. Source blanks
are skipped and retained. A temporary mark identifies the unique return cell;
source and destination anchors remain distinct control phases. -/

namespace PNP.TM.SelectiveReverseCopy

open PNP.Strings SegmentScan
open SparseWord (Word symbol bits)

def sourceState (b : Bool) : Fin 11 := if b then 2 else 1
def destinationState (b : Bool) : Fin 11 := if b then 4 else 3
def returnCopyState (b : Bool) : Fin 11 := if b then 6 else 5
def returnSourceState (b : Bool) : Fin 11 := if b then 8 else 7

def machine : TM 11 where
  start := 9
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .mark, .right⟩
    | 0, .one => ⟨.running 2, .mark, .right⟩
    | 0, .blank => ⟨.running 0, .blank, .left⟩
    | 0, .mark => ⟨.running 10, .mark, .right⟩
    | 1, .zero | 1, .one | 1, .blank => ⟨.running 1, s, .right⟩
    | 2, .zero | 2, .one | 2, .blank => ⟨.running 2, s, .right⟩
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
    | 7, .zero | 7, .one | 7, .blank => ⟨.running 7, s, .left⟩
    | 8, .zero | 8, .one | 8, .blank => ⟨.running 8, s, .left⟩
    | 7, .mark => ⟨.running 0, .zero, .left⟩
    | 8, .mark => ⟨.running 0, .one, .left⟩
    | 9, .zero | 9, .one | 9, .blank => ⟨.running 9, s, .right⟩
    | 9, .mark => ⟨.running 0, .mark, .left⟩
    | 10, .zero | 10, .one | 10, .blank => ⟨.running 10, s, .right⟩
    | 10, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩


def layout (pre rest : Word) (spare : Nat) (leftFrame rightFrame : List Symbol) : Tape :=
  fromLeft (rest.map symbol ++ .mark :: leftFrame)
    ((pre.map symbol).reverse ++ .mark ::
      ((bits pre).map bitToSymbol ++ List.replicate ((bits rest).length + spare) .blank ++ rightFrame))

def inputTape (word : Word) (spare : Nat) (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame)
    (word.map symbol ++ .mark :: (List.replicate ((bits word).length + spare) .blank ++ rightFrame))

def copiedTape (word : Word) (spare : Nat) (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight (.mark :: ((word.map symbol).reverse ++ .mark :: leftFrame))
    ((bits word).reverse.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame)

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

theorem copy_bit (pre rest : Word) (b : Bool) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre (some b :: rest) spare leftFrame rightFrame⟩
      (2 * pre.length + 2 * (bits pre).length + 5) =
      ⟨.running 0, layout (pre ++ [some b]) rest spare leftFrame rightFrame⟩ := by
  let sourceLeft := rest.map symbol ++ .mark :: leftFrame
  let tail := List.replicate ((bits rest).length + spare) Symbol.blank ++ rightFrame
  have hstart := step_right machine 0 (bitToSymbol b) .mark (.running (sourceState b)) sourceLeft
    ((pre.map symbol).reverse ++ .mark :: ((bits pre).map bitToSymbol ++ .blank :: tail)) (by cases b <;> rfl)
  have hsource := SparseWord.scan_right machine (sourceState b) pre.reverse (.mark :: sourceLeft)
    (.mark :: ((bits pre).map bitToSymbol ++ .blank :: tail)) (by intro a; cases b <;> cases a with
      | none => rfl
      | some a => cases a <;> rfl)
  simp only [List.map_reverse, List.reverse_reverse, List.length_reverse] at hsource
  have hsep := step_right machine (sourceState b) .mark .mark (.running (destinationState b))
    (pre.map symbol ++ .mark :: sourceLeft) ((bits pre).map bitToSymbol ++ .blank :: tail) (by cases b <;> rfl)
  have hdest := scan_bits_right (destinationState b) (bits pre)
    (.mark :: (pre.map symbol ++ .mark :: sourceLeft)) (.blank :: tail) (by intro a; cases b <;> cases a <;> rfl)
  have hw := step_left machine (destinationState b) .blank (bitToSymbol b) (.running (returnCopyState b))
    (((bits pre).map bitToSymbol).reverse ++ .mark :: (pre.map symbol ++ .mark :: sourceLeft)) tail (by cases b <;> rfl)
  have hback := scan_bits_left (returnCopyState b) (bits pre) (.mark :: (pre.map symbol ++ .mark :: sourceLeft))
    (bitToSymbol b :: tail) (by intro a; cases b <;> cases a <;> rfl)
  have hs := step_fromLeft machine (returnCopyState b) .mark .mark (.running (returnSourceState b))
    (pre.map symbol ++ .mark :: sourceLeft) ((bits pre).map bitToSymbol ++ bitToSymbol b :: tail) (by cases b <;> rfl)
  have hr := SparseWord.scan_left machine (returnSourceState b) pre.reverse (.mark :: sourceLeft)
    (.mark :: ((bits pre).map bitToSymbol ++ bitToSymbol b :: tail)) (by
      intro a; cases b <;> cases a with
      | none => rfl
      | some a => cases a <;> rfl)
  simp only [List.map_reverse, List.reverse_reverse, List.length_reverse] at hr
  have hh := step_left machine (returnSourceState b) .mark (bitToSymbol b) (.running 0) sourceLeft
    ((pre.map symbol).reverse ++ .mark :: ((bits pre).map bitToSymbol ++ bitToSymbol b :: tail)) (by cases b <;> rfl)
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (j := 1) hstart hsource)
    (k := 1) hsep) hdest) (k := 1) hw) hback) (k := 1) hs) hr) (k := 1) hh
  have htime : 1 + pre.length + 1 + (bits pre).length + 1 + (bits pre).length + 1 + pre.length + 1 =
      2 * pre.length + 2 * (bits pre).length + 5 := by omega
  rw [htime] at ht
  simpa [layout, sourceLeft, tail, SparseWord.symbol, List.replicate_succ, List.map_append, List.reverse_append,
    List.append_assoc, fromLeft, Nat.add_right_comm] using ht


theorem skip_blank (pre rest : Word) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running 0, layout pre (none :: rest) spare leftFrame rightFrame⟩ 1 =
      ⟨.running 0, layout (pre ++ [none]) rest spare leftFrame rightFrame⟩ := by
  have ht := step_fromLeft machine 0 .blank .blank (.running 0) (rest.map symbol ++ .mark :: leftFrame)
      ((pre.map symbol).reverse ++ .mark ::
        ((bits pre).map bitToSymbol ++ List.replicate ((bits rest).length + spare) .blank ++ rightFrame)) rfl
  simpa [layout, symbol, List.reverse_append, List.append_assoc] using ht

/-- Travel is bounded by the source span, including blanks. -/
theorem copy_to_anchor (pre rest : Word) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ rest.length * (4 * (pre.length + rest.length) + 5) ∧
      steps machine ⟨.running 0, layout pre rest spare leftFrame rightFrame⟩ k =
        ⟨.running 0, layout (pre ++ rest) [] spare leftFrame rightFrame⟩ := by
  induction rest generalizing pre with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a rest ih =>
      obtain ⟨k, hk, ht⟩ := ih (pre ++ [a])
      have hlen : (pre ++ [a]).length + rest.length = pre.length + (a :: rest).length := by simp; omega
      rw [hlen] at hk
      cases a with
      | none =>
          refine ⟨1 + k, ?_, ?_⟩
          · simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hk ⊢
            omega
          · simpa [List.append_assoc] using chain (skip_blank pre rest spare leftFrame rightFrame) ht
      | some b =>
          refine ⟨(2 * pre.length + 2 * (bits pre).length + 5) + k, ?_, ?_⟩
          · have hb := SparseWord.bits_length_le pre
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hk ⊢
            omega
          · simpa [List.append_assoc] using chain (copy_bit pre rest b spare leftFrame rightFrame) ht

theorem copy_run (word : Word) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 4 * word.length * word.length + 7 * word.length + 3 ∧
      steps machine ⟨.running machine.start, inputTape word spare leftFrame rightFrame⟩ k =
        ⟨.halted .accept, copiedTape word spare leftFrame rightFrame⟩ := by
  let tail := List.replicate ((bits word).length + spare) Symbol.blank ++ rightFrame
  have hseek := SparseWord.scan_right machine 9 word (.mark :: leftFrame) (.mark :: tail) (by
    intro a; cases a with | none => rfl | some b => cases b <;> rfl)
  have hturn := step_left machine 9 .mark .mark (.running 0) ((word.map symbol).reverse ++ .mark :: leftFrame) tail rfl
  obtain ⟨j, hj, hloop⟩ := copy_to_anchor [] word.reverse spare leftFrame rightFrame
  have hhome := step_right machine 0 .mark .mark (.running 10) leftFrame
    (word.map symbol ++ .mark :: ((bits word).reverse.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame)) rfl
  have hscan := SparseWord.scan_right machine 10 word (.mark :: leftFrame)
    (.mark :: ((bits word).reverse.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame)) (by
      intro a; cases a with | none => rfl | some b => cases b <;> rfl)
  have hend := step_right machine 10 .mark .mark (.halted .accept)
    ((word.map symbol).reverse ++ .mark :: leftFrame)
    ((bits word).reverse.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame) rfl
  have hfirst : steps machine ⟨.running machine.start, inputTape word spare leftFrame rightFrame⟩
      (word.length + 1) = ⟨.running 0, layout [] word.reverse spare leftFrame rightFrame⟩ := by
    simpa [inputTape, layout, List.map_reverse, tail] using chain hseek (k := 1) hturn
  have hfinal : steps machine ⟨.running 0, layout word.reverse [] spare leftFrame rightFrame⟩
      (1 + word.length + 1) = ⟨.halted .accept, copiedTape word spare leftFrame rightFrame⟩ := by
    simpa [layout, copiedTape, List.map_reverse] using chain (chain (j := 1) hhome hscan) (k := 1) hend
  simp only [List.length_nil, List.nil_append, List.length_reverse, Nat.zero_add] at hj hloop
  refine ⟨word.length + 1 + j + (1 + word.length + 1), ?_, chain (chain hfirst hloop) hfinal⟩
  simp only [Nat.mul_add, ← Nat.mul_assoc] at hj
  rw [Nat.mul_comm word.length 4] at hj
  omega

end PNP.TM.SelectiveReverseCopy
