import PNP.TM.SelectiveCopySpace
import PNP.TM.CounterPrepare

/-! Prepare the next list counter across a gap of erased fields. The selective
allocator and reversing copier retain the source gap but omit it from the copy,
so the existing finishing routine receives exactly its contiguous counters. -/

namespace PNP.TM.GapCounterPrepare

open PNP.Strings SegmentScan
open SparseWord (Word symbol bits)

def pair (bound gap count : Nat) : Word :=
  List.replicate bound (some true) ++ List.replicate gap none ++
    some false :: List.replicate count (some true)

theorem pair_length (bound gap count : Nat) : (pair bound gap count).length = bound + gap + count + 1 := by
  simp [pair]; omega

@[simp] theorem bits_pair (bound gap count : Nat) :
    bits (pair bound gap count) = CounterPrepare.pair bound count := by
  simp [pair, SparseWord.bits, CounterPrepare.pair]

def inputTape (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  BoundedUnary.layout 0 bound gap (input.map bitToSymbol ++ [.blank]) leftFrame

def packMachine : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one | 0, .blank => ⟨.running 0, s, .right⟩
    | 0, .mark => ⟨.running 1, .zero, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .zero => ⟨.running 2, .mark, .left⟩
    | 2, .zero | 2, .one | 2, .blank => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩


def copyFrame (bound gap count : Nat) (leftFrame : List Symbol) : List Symbol :=
  ((pair bound gap count).map symbol).reverse ++ .mark :: leftFrame

def tailMachine : TM 44 := seq SelectiveCopySpace.copyMachine CounterPrepare.finishMachine
def machine : TM 47 := seq packMachine tailMachine

def rejectTape (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (List.replicate input.length .one ++ .zero ::
    (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: leftFrame)) [.blank]

def resultTape (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => rejectTape bound gap input leftFrame
  | some (count, suffix) => ValidatedFields.layout 0 count bound 0
      (suffix.map bitToSymbol ++ [.blank]) (copyFrame bound gap count leftFrame)

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem pack_exact (bound gap count : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    steps packMachine ⟨.running packMachine.start, inputTape bound gap (PrefixCode.encodeNat count ++ suffix) leftFrame⟩
      (2 * (bound + gap + count) + 4) =
      ⟨.halted .accept, SelectiveCopySpace.explicitInputTape (pair bound gap count) suffix leftFrame⟩ := by
  let tail := suffix.map bitToSymbol ++ [Symbol.blank]
  have hb := scan_right packMachine 0 id (List.replicate bound .one ++ List.replicate gap .blank) (.mark :: leftFrame)
    (.mark :: (List.replicate count .one ++ .zero :: tail)) (by
      intro s hs; rcases List.mem_append.mp hs with hs | hs <;>
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> rfl)
  have hm := step_right packMachine 0 .mark .zero (.running 1)
    (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: leftFrame) (List.replicate count .one ++ .zero :: tail) rfl
  have hc := scan_right packMachine 1 id (List.replicate count .one)
    (.zero :: (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: leftFrame)) (.zero :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  let word := (pair bound gap count).map symbol
  have hz := step_left packMachine 1 .zero .mark (.running 2) (word.reverse ++ .mark :: leftFrame) tail rfl
  have hr := scan_left packMachine 2 id word.reverse (.mark :: leftFrame) (.mark :: tail) (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    cases b with | none => rfl | some b => cases b <;> rfl)
  have he := step_right packMachine 2 .mark .mark (.halted .accept) leftFrame (word ++ .mark :: tail) rfl
  simp only [List.map_id, List.reverse_append, List.reverse_replicate, List.length_append, List.length_replicate] at hb hc
  have hf := chain (chain (chain hb (k := 1) hm) hc) (k := 1)
    (by simpa [word, pair, symbol, bitToSymbol, List.reverse_append, List.reverse_cons, List.append_assoc] using hz)
  have hf' : steps packMachine
      ⟨.running 0, fromRight (.mark :: leftFrame)
        (List.replicate bound .one ++ List.replicate gap .blank ++ .mark :: (List.replicate count .one ++ .zero :: tail))⟩
      (bound + gap + 1 + count + 1) = ⟨.running 2, fromLeft (word.reverse ++ .mark :: leftFrame) (.mark :: tail)⟩ := by
    simpa [word, pair, symbol, bitToSymbol, List.reverse_append, List.reverse_cons, List.append_assoc] using hf
  have ht := chain hf' (chain hr (k := 1) (by simpa using he))
  have htime : bound + gap + 1 + count + 1 + (word.reverse.length + 1) = 2 * (bound + gap + count) + 4 := by
    simp [word, pair]; omega
  rw [htime] at ht
  simpa [inputTape, BoundedUnary.layout, SelectiveCopySpace.explicitInputTape, word,
    PrefixCode.encodeNat, symbol, bitToSymbol, tail, List.append_assoc] using ht

theorem pack_reject (bound gap : Nat) (input : BitString) (leftFrame : List Symbol)
    (h : PrefixCode.parseNat input = none) :
    steps packMachine ⟨.running packMachine.start, inputTape bound gap input leftFrame⟩ (bound + gap + input.length + 2) =
      ⟨.halted .reject, rejectTape bound gap input leftFrame⟩ := by
  have hb := scan_right packMachine 0 id (List.replicate bound .one ++ List.replicate gap .blank) (.mark :: leftFrame)
    (.mark :: (input.map bitToSymbol ++ [.blank])) (by
      intro s hs; rcases List.mem_append.mp hs with hs | hs <;>
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> rfl)
  have hm := step_right packMachine 0 .mark .zero (.running 1)
    (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: leftFrame) (input.map bitToSymbol ++ [.blank]) rfl
  have hc := scan_right packMachine 1 id (List.replicate input.length .one)
    (.zero :: (List.replicate gap .blank ++ List.replicate bound .one ++ .mark :: leftFrame)) [.blank] (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hbits := congrArg (List.map bitToSymbol) ((PrefixCode.parseNat_none_iff input).mp h)
  simp only [List.map_replicate, bitToSymbol] at hbits
  simp only [List.map_id, List.reverse_append, List.reverse_replicate, List.length_append, List.length_replicate] at hb hc
  have hh : steps packMachine ⟨.running 1, rejectTape bound gap input leftFrame⟩ 1 =
      ⟨.halted .reject, rejectTape bound gap input leftFrame⟩ := by rfl
  have ht := chain (chain (chain hb (k := 1) hm) (by simpa only [hbits] using hc)) hh
  have htime : bound + gap + 1 + input.length + 1 = bound + gap + input.length + 2 := by omega
  rw [htime] at ht
  simpa [inputTape, BoundedUnary.layout, List.append_assoc] using ht


theorem parsed_run (bound gap count : Nat) (input suffix : BitString) (leftFrame : List Symbol)
    (hparse : PrefixCode.parseNat input = some (count, suffix)) :
    ∃ k, k ≤ 7 * (bound + gap + count + suffix.length + 5) * (bound + gap + count + suffix.length + 5) ∧
      steps machine ⟨.running machine.start, inputTape bound gap input leftFrame⟩ k =
        ⟨.halted .accept, ValidatedFields.layout 0 count bound 0 (suffix.map bitToSymbol ++ [.blank])
          (copyFrame bound gap count leftFrame)⟩ := by
  have hfinish : steps CounterPrepare.finishMachine ⟨.running CounterPrepare.finishMachine.start,
      SelectiveReverseCopy.copiedTape (pair bound gap count) 1 leftFrame (suffix.map bitToSymbol)⟩
      (2 * (count + bound + suffix.length) + 6) =
      ⟨.halted .accept, ValidatedFields.layout 0 count bound 0 (suffix.map bitToSymbol ++ [.blank])
        (copyFrame bound gap count leftFrame)⟩ := by
    simpa [SelectiveReverseCopy.copiedTape, CounterPrepare.pair_reverse, CounterPrepare.finishInput, copyFrame] using
      CounterPrepare.finish_exact count bound suffix (copyFrame bound gap count leftFrame)
  obtain ⟨i, hi, ht⟩ := SelectiveCopySpace.copy_run (pair bound gap count) suffix leftFrame
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs SelectiveCopySpace.copyMachine CounterPrepare.finishMachine _ _ _ i
    (2 * (count + bound + suffix.length) + 6) .accept ht hfinish
  have hp := pack_exact bound gap count suffix leftFrame
  rw [PrefixCode.parseNat_reconstruct input count suffix hparse] at hp
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs packMachine tailMachine _ _ _ (2 * (bound + gap + count) + 4) j .accept hp hu
  let size := bound + gap + count + suffix.length + 5
  have heq : (pair bound gap count).length + suffix.length + 4 = size := by rw [pair_length]; omega
  rw [heq] at hi
  have hlinear : 2 * (bound + gap + count) + 4 + (2 * (count + bound + suffix.length) + 6) ≤ 4 * size := by omega
  have hsq := Nat.mul_le_mul_right size (show 4 ≤ size by omega)
  refine ⟨k, ?_, hv⟩
  change k ≤ 7 * size * size
  simp only [Nat.mul_assoc] at hi ⊢
  omega

theorem run (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 7 * (bound + gap + input.length + 5) * (bound + gap + input.length + 5) ∧
      steps machine ⟨.running machine.start, inputTape bound gap input leftFrame⟩ k =
        ⟨.halted (if (PrefixCode.parseNat input).isSome then .accept else .reject), resultTape bound gap input leftFrame⟩ := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      obtain ⟨k, hk, ht⟩ := seq_bounded_reject packMachine tailMachine _ _ (bound + gap + input.length + 2)
        (pack_reject bound gap input leftFrame hp)
      refine ⟨k, ?_, by simpa only [resultTape, hp] using ht⟩
      have hm := Nat.mul_le_mul_left (7 * (bound + gap + input.length + 5))
        (show 1 ≤ bound + gap + input.length + 5 by omega)
      simp only [Nat.mul_one] at hm
      omega
  | some parsed =>
      obtain ⟨count, suffix⟩ := parsed
      obtain ⟨k, hk, ht⟩ := parsed_run bound gap count input suffix leftFrame hp
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count suffix hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      have hm := Nat.mul_le_mul
        (show 7 * (bound + gap + count + suffix.length + 5) ≤ 7 * (bound + gap + input.length + 5) by omega)
        (show bound + gap + count + suffix.length + 5 ≤ bound + gap + input.length + 5 by omega)
      exact ⟨k, Nat.le_trans hk hm, by simpa only [resultTape, hp] using ht⟩

theorem keepsFrames_outer (bound gap count : Nat) (leftFrame : List Symbol) (tape : Tape)
    (h : UnaryLookup.KeepsFrames (copyFrame bound gap count leftFrame) [] tape) :
    UnaryLookup.KeepsFrames leftFrame [] tape := by
  obtain ⟨before, after, hl, hr⟩ := h
  refine ⟨before ++ .mark :: ((pair bound gap count).map symbol).reverse, after, ?_, hr⟩
  simpa only [copyFrame, List.append_assoc, List.cons_append] using hl

theorem result_keepsFrames (bound gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (resultTape bound gap input leftFrame) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      simp only [resultTape, hp]
      refine ⟨List.replicate input.length .one ++ .zero ::
        (List.replicate gap .blank ++ List.replicate bound .one), [], ?_, rfl⟩
      simp [rejectTape, fromRight, List.append_assoc]
  | some parsed =>
      obtain ⟨count, suffix⟩ := parsed
      simpa only [resultTape, hp] using keepsFrames_outer bound gap count leftFrame _
        (ValidatedFields.layout_keepsFrames 0 count bound 0 suffix (copyFrame bound gap count leftFrame) [])

end PNP.TM.GapCounterPrepare
