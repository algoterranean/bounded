import PNP.Intuitionistic.CellBitmap
import PNP.Intuitionistic.PinnedRowSource

/-! Generate the complete cell part of the initial tableau row from the actual
binary input and a unary padding count. The input and count are preserved;
no precomputed cell bitmap is supplied. -/
namespace PNP.Intuitionistic.SATArithmetic.InitialCellBitmap

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity
open PNP.TM.RemoteUnaryAppend

abbrev glyph := CellBitmap.glyph

def rest (input : BitString) (base : Nat) (word : BitString) (capacity : Nat) (right : List Symbol) : List Symbol :=
  input.map bitToSymbol ++ .mark :: RemoteAdd.suffix base word capacity right

def inputTape (padding : Nat) (input : BitString) (base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) : Tape :=
  FramedSourceLoop.inputTape padding (rest input base word capacity right) left

def back (s : Symbol) : TM 22 := seq (CellBitmap.writer s) BinarySpan.outward
def body (s : Symbol) : TM 24 := seq BinarySpan.inward (back s)

theorem body_run (s : Symbol) (input : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 8 * base + 8 * word.length + 2 * input.length + 36 ∧
      steps (body s) ⟨.running (body s).start, BinarySpan.tape input (RemoteAdd.suffix base word (spare + 4) right) left⟩ k =
        ⟨.halted .accept, BinarySpan.tape input (RemoteAdd.suffix base (word ++ glyph s) spare right) left⟩ := by
  obtain ⟨a, ha, ht⟩ := CellBitmap.writer_run s base word spare (BinarySpan.frame input left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs (CellBitmap.writer s) BinarySpan.outward _ _ _ a (input.length + 2) .accept
    ht (BinarySpan.outward_run input (RemoteAdd.suffix base (word ++ glyph s) spare right) left)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs BinarySpan.inward (back s) _ _ _ (input.length + 2) b .accept
    (BinarySpan.inward_run input (RemoteAdd.suffix base word (spare + 4) right) left) hu
  exact ⟨k, by omega, hr⟩

def paddingBits : Nat → BitString
  | 0 => []
  | count + 1 => paddingBits count ++ glyph .blank

theorem paddingBits_length (count : Nat) : (paddingBits count).length = 4 * count := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [paddingBits, List.length_append, CellBitmap.glyph_length, ih]; omega

theorem paddingBits_eq (count : Nat) : paddingBits count = (List.replicate count Symbol.blank).flatMap glyph := by
  induction count with
  | zero => rfl
  | succ count ih => rw [paddingBits, ih, List.replicate_succ', List.flatMap_append]; rfl

def padding : TM 29 := FramedFor.controller (body .blank)
def paddingRuntime (count inputLength base written : Nat) : Nat :=
  count * (8 * base + 8 * written + 34 * count + 2 * inputLength + 40) + 2

theorem padding_run (count : Nat) (input : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ paddingRuntime count input.length base word.length ∧
      steps padding ⟨.running padding.start, inputTape count input base word (4 * count + spare) left right⟩ k =
        ⟨.halted .accept, BinarySpan.tape input (RemoteAdd.suffix base (word ++ paddingBits count) spare right)
          (innerFrame count left)⟩ := by
  let data := fun i => rest input base (word ++ paddingBits i) (4 * (count - i) + spare) right
  let bound := 8 * base + 8 * (word.length + 4 * count) + 2 * input.length + 36
  obtain ⟨k, hk, ht⟩ := FramedSourceLoop.run (body .blank) data count bound left (by
    intro i hi frame
    obtain ⟨j, hj, hr⟩ := body_run .blank input base (word ++ paddingBits i)
      (4 * (count - (i + 1)) + spare) frame right
    refine ⟨j, ?_, ?_⟩
    · simp only [List.length_append, paddingBits_length] at hj
      dsimp [bound]
      omega
    · have hcap : 4 * (count - (i + 1)) + spare + 4 = 4 * (count - i) + spare := by omega
      simpa only [data, rest, BinarySpan.tape, hcap, paddingBits, List.append_assoc] using hr)
  refine ⟨k, ?_, ?_⟩
  · have he : bound + 2 * count + 4 = 8 * base + 8 * word.length + 34 * count + 2 * input.length + 40 := by
      dsimp [bound]; omega
    rwa [he] at hk
  · simpa only [data, rest, inputTape, BinarySpan.tape, paddingBits, List.append_nil, Nat.sub_zero,
      Nat.sub_self, Nat.mul_zero, Nat.zero_add] using ht

def outerBack (s : Symbol) : TM 26 := seq (body s) RemoteUnaryAppend.outward
def outer (s : Symbol) : TM 28 := seq RemoteUnaryAppend.inward (outerBack s)

theorem outer_run (s : Symbol) (count : Nat) (input : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 8 * base + 8 * word.length + 2 * input.length + 2 * count + 40 ∧
      steps (outer s) ⟨.running (outer s).start, inputTape count input base word (spare + 4) left right⟩ k =
        ⟨.halted .accept, inputTape count input base (word ++ glyph s) spare left right⟩ := by
  obtain ⟨a, ha, ht⟩ := body_run s input base word spare (innerFrame count left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs (body s) RemoteUnaryAppend.outward _ _ _ a (count + 2) .accept
    ht (FramedSourceLoop.outward_run count (rest input base (word ++ glyph s) spare right) left)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs RemoteUnaryAppend.inward (outerBack s) _ _ _ (count + 2) b .accept
    (FramedSourceLoop.inward_run count (rest input base word (spare + 4) right) left) hu
  exact ⟨k, by omega, hr⟩

/-- Enter the binary source, map its cells, and restore its left anchor. -/
def mapBack : TM 55 := seq CellBitmap.machine BinarySpan.outward
def mapInput : TM 56 := seq PinnedRowSource.enter mapBack

theorem mapInput_run (input : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ CellBitmap.runtime base input.length word.length + input.length + 3 ∧
      steps mapInput ⟨.running mapInput.start, BinarySpan.tape input (RemoteAdd.suffix base word (4 * input.length + spare) right) left⟩ k =
        ⟨.halted .accept, BinarySpan.tape input (RemoteAdd.suffix base (word ++ CellBitmap.bits input) spare right) left⟩ := by
  obtain ⟨a, ha, ht⟩ := CellBitmap.run input base word spare (.mark :: left) right
  have hframe : (input.map bitToSymbol).reverse ++ .mark :: left = BinarySpan.frame input left := rfl
  rw [hframe] at ht
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs CellBitmap.machine BinarySpan.outward _ _ _ a (input.length + 2) .accept
    ht (BinarySpan.outward_run input (RemoteAdd.suffix base (word ++ CellBitmap.bits input) spare right) left)
  have he : steps PinnedRowSource.enter ⟨.running PinnedRowSource.enter.start,
      BinarySpan.tape input (RemoteAdd.suffix base word (4 * input.length + spare) right) left⟩ 1 =
      ⟨.halted .accept, CellBitmap.cursor input base word (4 * input.length + spare) (.mark :: left) right⟩ := by
    cases input <;> rfl
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs PinnedRowSource.enter mapBack _ _ _ 1 b .accept he hu
  exact ⟨k, by omega, hr⟩

def finish : TM 22 := seq BinarySpan.inward (CellBitmap.writer .mark)
def secondPadding : TM 51 := seq padding finish
def rewind : TM 53 := seq RemoteUnaryAppend.outward secondPadding
def mapThenFinish : TM 109 := seq mapInput rewind
def firstPadding : TM 138 := seq padding mapThenFinish
def machine : TM 166 := seq (outer .mark) firstPadding

def bits (count : Nat) (input : BitString) : BitString :=
  glyph .mark ++ paddingBits count ++ CellBitmap.bits input ++ paddingBits count ++ glyph .mark

def runtime (count inputLength base written : Nat) : Nat :=
  (8 * base + 8 * written + 2 * inputLength + 2 * count + 40) +
  paddingRuntime count inputLength base (written + 4) +
  (CellBitmap.runtime base inputLength (written + 4 + 4 * count) + inputLength + 3) +
  (count + 2) +
  paddingRuntime count inputLength base (written + 4 + 4 * count + 4 * inputLength) +
  (inputLength + 2) + (8 * base + 8 * (written + 4 + 8 * count + 4 * inputLength) + 32)

theorem bits_length (count : Nat) (input : BitString) :
    (bits count input).length = 8 * count + 4 * input.length + 8 := by
  simp only [bits, List.length_append, CellBitmap.glyph_length, paddingBits_length, CellBitmap.bits_length]
  omega

theorem run (count : Nat) (input : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count input.length base word.length ∧
      steps machine ⟨.running machine.start, inputTape count input base word ((bits count input).length + spare) left right⟩ k =
        ⟨.halted .accept, layout base (word ++ bits count input) spare (BinarySpan.frame input (innerFrame count left)) right⟩ := by
  let frame := innerFrame count left
  let w1 := word ++ glyph .mark
  let w2 := w1 ++ paddingBits count
  let w3 := w2 ++ CellBitmap.bits input
  let w4 := w3 ++ paddingBits count
  obtain ⟨a, ha, ht⟩ := CellBitmap.writer_run .mark base w4 spare (BinarySpan.frame input frame) right
  obtain ⟨b, hb, hbRun⟩ := seq_bounded_runs BinarySpan.inward (CellBitmap.writer .mark) _ _ _ (input.length + 2) a .accept
    (BinarySpan.inward_run input (RemoteAdd.suffix base w4 (spare + 4) right) frame) ht
  obtain ⟨c, hc, hcRun⟩ := padding_run count input base w3 (spare + 4) left right
  obtain ⟨d, hd, hdRun⟩ := seq_bounded_runs padding finish _ _ _ c b .accept hcRun hbRun
  obtain ⟨e, he, heRun⟩ := seq_bounded_runs RemoteUnaryAppend.outward secondPadding _ _ _ (count + 2) d .accept
    (FramedSourceLoop.outward_run count (rest input base w3 (4 * count + (spare + 4)) right) left) hdRun
  obtain ⟨f, hf, hfRun⟩ := mapInput_run input base w2 (4 * count + (spare + 4)) frame right
  obtain ⟨g, hg, hgRun⟩ := seq_bounded_runs mapInput rewind _ _ _ f e .accept hfRun heRun
  obtain ⟨h, hh, hhRun⟩ := padding_run count input base w1 (4 * input.length + (4 * count + (spare + 4))) left right
  obtain ⟨i, hi, hiRun⟩ := seq_bounded_runs padding mapThenFinish _ _ _ h g .accept hhRun hgRun
  obtain ⟨j, hj, hjRun⟩ := outer_run .mark count input base word (4 * count + (4 * input.length + (4 * count + (spare + 4)))) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (outer .mark) firstPadding _ _ _ j i .accept hjRun hiRun
  refine ⟨k, ?_, ?_⟩
  · simp only [w1, w2, w3, w4, List.length_append, CellBitmap.glyph_length, paddingBits_length,
      CellBitmap.bits_length] at ha hc hf hh hj
    have hlen : word.length + 4 + 4 * count + 4 * input.length + 4 * count = word.length + 4 + 8 * count + 4 * input.length := by omega
    rw [hlen] at ha
    simp only [runtime]
    omega
  · have hcap : 4 * count + (4 * input.length + (4 * count + (spare + 4))) + 4 =
        (bits count input).length + spare := by rw [bits_length]; omega
    simpa only [hcap, w4, w3, w2, w1, frame, bits, List.append_assoc] using hr

def polynomial : Polynomial := [116, 282, 134]

theorem runtime_le (count inputLength base written n : Nat) (h : count + inputLength + base + written ≤ n) :
    runtime count inputLength base written ≤ polynomial.eval n := by
  have h1 : paddingRuntime count inputLength base (written + 4) ≤ n * (34 * n + 72) + 2 := by
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul (show count ≤ n by omega)
    omega
  have h2 : CellBitmap.runtime base inputLength (written + 4 + 4 * count) ≤ n * (34 * n + 71) + 1 := by
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul (show inputLength ≤ n by omega)
    omega
  have h3 : paddingRuntime count inputLength base (written + 4 + 4 * count + 4 * inputLength) ≤ n * (66 * n + 72) + 2 := by
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul (show count ≤ n by omega)
    omega
  have he : polynomial.eval n = n * (34 * n + 72) + n * (34 * n + 71) + n * (66 * n + 72) + 67 * n + 116 := by
    simp only [polynomial, Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.mul_add,
      Nat.mul_comm]
    simp only [← Nat.mul_assoc]
    omega
  rw [he]
  simp only [runtime]
  omega

theorem input_blank_tail (count : Nat) (input : BitString) (base : Nat) (word : BitString)
    (capacity : Nat) (left : List Symbol) :
    TapeEquiv (inputTape count input base word capacity left []) (inputTape count input base word 0 left []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have ht := trailing_blanks_equiv (List.replicate count Symbol.one ++ .mark ::
    (input.map bitToSymbol ++ .mark :: (List.replicate base .one ++ .mark :: word.map bitToSymbol))) capacity
  simpa [inputTape, FramedSourceLoop.inputTape, rest, RemoteAdd.suffix, fromRight, List.append_assoc] using ht

theorem run_blank_tail (count : Nat) (input : BitString) (base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime count input.length base word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape count input base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout base (word ++ bits count input) 0 (BinarySpan.frame input (innerFrame count left)) []) := by
  obtain ⟨k, hk, ht⟩ := run count input base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (input_blank_tail count input base word ((bits count input).length + 0) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 0 _)⟩

theorem initial_cells (M : EffNTM n) (input : BitString) (clock : Nat) :
    FiniteWindow.cells (WindowHistory.initial M input clock).tape =
      [.mark] ++ List.replicate (clock + 1) .blank ++ input.map bitToSymbol ++
        List.replicate (clock + 1) .blank ++ [.mark] := by
  have hc (left tail : List Symbol) (ht : tail ≠ []) :
      FiniteWindow.cells (fromRight left tail) = left.reverse ++ tail := by
    cases tail with
    | nil => contradiction
    | cons s tail => rfl
  change FiniteWindow.cells (fromRight _ _) = _
  rw [hc _ _ (by simp)]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.reverse_replicate, List.cons_append, List.append_assoc]

theorem bits_initial_cells (M : EffNTM n) (input : BitString) (clock : Nat) :
    bits (clock + 1) input = (FiniteWindow.cells (WindowHistory.initial M input clock).tape).flatMap glyph := by
  rw [initial_cells]
  simp only [bits, paddingBits_eq, CellBitmap.bits, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatMap_map, List.append_assoc]

end PNP.Intuitionistic.SATArithmetic.InitialCellBitmap
