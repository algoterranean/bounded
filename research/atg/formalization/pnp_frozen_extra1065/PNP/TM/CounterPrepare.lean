import PNP.TM.BinaryReverseCopy
import PNP.TM.ReserveCopySpace
import PNP.TM.ValidatedFields

/-!
# Prepare an item counter before an existing validity bound

Entry: `mark | bound ones | mark | raw count header and payload | blank`.
Read the count, pack the counters as the binary word `1^B 0 1^C`, allocate
space, and reverse-copy that word. Install the two internal marks and restore
an explicit trailing blank. The 47-state machine then returns at the exact
entry of `ValidatedFields`, including on zero counts and zero bounds.
-/

namespace PNP.TM.CounterPrepare

open PNP.Strings SegmentScan

def pair (bound count : Nat) : BitString := List.replicate bound true ++ false :: List.replicate count true

theorem pair_length (bound count : Nat) : (pair bound count).length = bound + count + 1 := by
  simp [pair]; omega

theorem pair_reverse (bound count : Nat) : (pair bound count).reverse = pair count bound := by
  simp [pair, List.reverse_append, List.reverse_cons, List.append_assoc]

def inputTape (bound : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  BoundedUnary.layout 0 bound 0 (input.map bitToSymbol ++ [.blank]) leftFrame

def packMachine : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 0, .one, .right⟩
    | 0, .mark => ⟨.running 1, .zero, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .zero => ⟨.running 2, .mark, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def finishMachine : TM 6 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 0, .one, .right⟩
    | 0, .zero => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .blank => ⟨.running 2, .mark, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 2, .blank => ⟨.running 3, .blank, .left⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .left⟩
    | 3, .mark => ⟨.running 4, .mark, .left⟩
    | 4, .one => ⟨.running 4, .one, .left⟩
    | 4, .mark => ⟨.running 5, .mark, .left⟩
    | 5, .one => ⟨.running 5, .one, .left⟩
    | 5, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def finishInput (count bound : Nat) (suffix : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame) ((pair count bound).map bitToSymbol ++ .blank :: suffix.map bitToSymbol)

def copyFrame (bound count : Nat) (leftFrame : List Symbol) : List Symbol :=
  ((pair bound count).map bitToSymbol).reverse ++ .mark :: leftFrame

def tailMachine : TM 44 := seq ReserveCopySpace.machine (seq BinaryReverseCopy.machine finishMachine)
def machine : TM 47 := seq packMachine tailMachine

def rejectTape (bound : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (List.replicate input.length .one ++ .zero :: (List.replicate bound .one ++ .mark :: leftFrame)) [.blank]

def resultTape (bound : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => rejectTape bound input leftFrame
  | some (count, suffix) => ValidatedFields.layout 0 count bound 0
      (suffix.map bitToSymbol ++ [.blank]) (copyFrame bound count leftFrame)

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem pack_exact (bound count : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    steps packMachine ⟨.running packMachine.start, inputTape bound (PrefixCode.encodeNat count ++ suffix) leftFrame⟩
      (2 * (bound + count) + 4) =
      ⟨.halted .accept, ReserveCopySpace.explicitInputTape (pair bound count) suffix leftFrame⟩ := by
  let tail := suffix.map bitToSymbol ++ [Symbol.blank]
  have hb := scan_right packMachine 0 id (List.replicate bound .one) (.mark :: leftFrame)
    (.mark :: (List.replicate count .one ++ .zero :: tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hm := step_right packMachine 0 .mark .zero (.running 1)
    (List.replicate bound .one ++ .mark :: leftFrame) (List.replicate count .one ++ .zero :: tail) rfl
  have hc := scan_right packMachine 1 id (List.replicate count .one)
    (.zero :: (List.replicate bound .one ++ .mark :: leftFrame)) (.zero :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  let word := (pair bound count).map bitToSymbol
  have hz := step_left packMachine 1 .zero .mark (.running 2) (word.reverse ++ .mark :: leftFrame) tail rfl
  have hr := scan_left packMachine 2 id word.reverse (.mark :: leftFrame) (.mark :: tail) (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    cases b <;> rfl)
  have he := step_right packMachine 2 .mark .mark (.halted .accept) leftFrame (word ++ .mark :: tail) rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hb hc
  have hf := chain (chain (chain hb (k := 1) hm) hc) (k := 1)
    (by simpa [word, pair, bitToSymbol, List.reverse_append, List.reverse_cons, List.append_assoc] using hz)
  have hf' : steps packMachine
      ⟨.running 0, fromRight (.mark :: leftFrame)
        (List.replicate bound .one ++ .mark :: (List.replicate count .one ++ .zero :: tail))⟩
      (bound + 1 + count + 1) = ⟨.running 2, fromLeft (word.reverse ++ .mark :: leftFrame) (.mark :: tail)⟩ := by
    simpa [word, pair, bitToSymbol, List.reverse_append, List.reverse_cons, List.append_assoc] using hf
  have ht := chain hf' (chain hr (k := 1) (by simpa using he))
  have htime : bound + 1 + count + 1 + (word.reverse.length + 1) = 2 * (bound + count) + 4 := by
    simp [word, pair]; omega
  rw [htime] at ht
  simpa [inputTape, BoundedUnary.layout, ReserveCopySpace.explicitInputTape, word,
    PrefixCode.encodeNat, bitToSymbol, tail, List.append_assoc] using ht

theorem pack_reject (bound : Nat) (input : BitString) (leftFrame : List Symbol)
    (h : PrefixCode.parseNat input = none) :
    steps packMachine ⟨.running packMachine.start, inputTape bound input leftFrame⟩ (bound + input.length + 2) =
      ⟨.halted .reject, rejectTape bound input leftFrame⟩ := by
  have hb := scan_right packMachine 0 id (List.replicate bound .one) (.mark :: leftFrame)
    (.mark :: (input.map bitToSymbol ++ [.blank])) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hm := step_right packMachine 0 .mark .zero (.running 1)
    (List.replicate bound .one ++ .mark :: leftFrame) (input.map bitToSymbol ++ [.blank]) rfl
  have hc := scan_right packMachine 1 id (List.replicate input.length .one)
    (.zero :: (List.replicate bound .one ++ .mark :: leftFrame)) [.blank] (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hbits := congrArg (List.map bitToSymbol) ((PrefixCode.parseNat_none_iff input).mp h)
  simp only [List.map_replicate, bitToSymbol] at hbits
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hb hc
  have hh : steps packMachine ⟨.running 1, rejectTape bound input leftFrame⟩ 1 =
      ⟨.halted .reject, rejectTape bound input leftFrame⟩ := by rfl
  have ht := chain (chain (chain hb (k := 1) hm) (by simpa only [hbits] using hc)) hh
  have htime : bound + 1 + input.length + 1 = bound + input.length + 2 := by omega
  rw [htime] at ht
  simpa [inputTape, BoundedUnary.layout] using ht

/-- Install the internal marks, visit the suffix terminator, and return to the
    item counter. Visiting the terminator restores the explicit trailing blank. -/
theorem finish_exact (count bound : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    steps finishMachine ⟨.running finishMachine.start, finishInput count bound suffix leftFrame⟩
      (2 * (count + bound + suffix.length) + 6) =
      ⟨.halted .accept, ValidatedFields.layout 0 count bound 0 (suffix.map bitToSymbol ++ [.blank]) leftFrame⟩ := by
  let countLeft := List.replicate count Symbol.one ++ .mark :: leftFrame
  let boundLeft := List.replicate bound Symbol.one ++ .mark :: countLeft
  have hc := scan_right finishMachine 0 id (List.replicate count .one) (.mark :: leftFrame)
    (.zero :: (List.replicate bound .one ++ .blank :: suffix.map bitToSymbol)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hz := step_right finishMachine 0 .zero .mark (.running 1) countLeft
    (List.replicate bound .one ++ .blank :: suffix.map bitToSymbol) rfl
  have hb := scan_right finishMachine 1 id (List.replicate bound .one) (.mark :: countLeft)
    (.blank :: suffix.map bitToSymbol) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hm := step_right finishMachine 1 .blank .mark (.running 2) boundLeft (suffix.map bitToSymbol) rfl
  have hs := scan_right finishMachine 2 id (suffix.map bitToSymbol) (.mark :: boundLeft) [] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  have ht := step_left finishMachine 2 .blank .blank (.running 3)
    ((suffix.map bitToSymbol).reverse ++ .mark :: boundLeft) [] rfl
  have hr := scan_left finishMachine 3 id (suffix.map bitToSymbol).reverse (.mark :: boundLeft) [.blank] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  have hcursor := step_fromLeft finishMachine 3 .mark .mark (.running 4) boundLeft
    (suffix.map bitToSymbol ++ [.blank]) rfl
  have hbb := scan_left finishMachine 4 id (List.replicate bound .one) (.mark :: countLeft)
    (.mark :: (suffix.map bitToSymbol ++ [.blank])) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hinner := step_fromLeft finishMachine 4 .mark .mark (.running 5) countLeft
    (List.replicate bound .one ++ .mark :: (suffix.map bitToSymbol ++ [.blank])) rfl
  have hcc := scan_left finishMachine 5 id (List.replicate count .one) (.mark :: leftFrame)
    (.mark :: (List.replicate bound .one ++ .mark :: (suffix.map bitToSymbol ++ [.blank]))) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hhome := step_right finishMachine 5 .mark .mark (.halted .accept) leftFrame
    (List.replicate count .one ++ .mark :: (List.replicate bound .one ++ .mark :: (suffix.map bitToSymbol ++ [.blank]))) rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, List.reverse_reverse,
    List.length_reverse, List.length_map, List.append_nil] at hc hb hs hr hbb hcc
  have hfirst := chain (chain (chain (chain (chain (chain hc (k := 1) hz) hb) (k := 1) hm) hs) (k := 1) ht) hr
  have hback := chain (chain (chain (chain hfirst (k := 1) hcursor) hbb) (k := 1) hinner) hcc
  have hfull := chain hback (k := 1) hhome
  have htime : count + 1 + bound + 1 + suffix.length + 1 + suffix.length + 1 + bound + 1 + count + 1 =
      2 * (count + bound + suffix.length) + 6 := by omega
  rw [htime] at hfull
  simpa [finishInput, pair, bitToSymbol, ValidatedFields.layout, List.append_assoc] using hfull

def prepareTime (bound count suffixSize : Nat) : Nat :=
  2 * (bound + count) + 4 + ReserveCopySpace.reserveTime (bound + count + 1) suffixSize +
    ((bound + count + 1) * (2 * (bound + count + 1) + 5) + 3) + 2 * (count + bound + suffixSize) + 6

theorem parsed_run (bound count : Nat) (input suffix : BitString) (leftFrame : List Symbol)
    (hparse : PrefixCode.parseNat input = some (count, suffix)) :
    ∃ k, k ≤ prepareTime bound count suffix.length ∧
      steps machine ⟨.running machine.start, inputTape bound input leftFrame⟩ k =
        ⟨.halted .accept, ValidatedFields.layout 0 count bound 0 (suffix.map bitToSymbol ++ [.blank])
          (copyFrame bound count leftFrame)⟩ := by
  have hfinish : steps finishMachine ⟨.running finishMachine.start,
      BinaryReverseCopy.copiedTape (pair bound count) 1 leftFrame (suffix.map bitToSymbol)⟩
      (2 * (count + bound + suffix.length) + 6) =
      ⟨.halted .accept, ValidatedFields.layout 0 count bound 0 (suffix.map bitToSymbol ++ [.blank])
        (copyFrame bound count leftFrame)⟩ := by
    simpa [BinaryReverseCopy.copiedTape, pair_reverse, finishInput, copyFrame] using
      finish_exact count bound suffix (copyFrame bound count leftFrame)
  obtain ⟨i, hi, ht⟩ := seq_bounded_runs BinaryReverseCopy.machine finishMachine _ _ _
    ((pair bound count).length * (2 * (pair bound count).length + 5) + 3)
    (2 * (count + bound + suffix.length) + 6) .accept
    (BinaryReverseCopy.copy_exact (pair bound count) 1 leftFrame (suffix.map bitToSymbol)) hfinish
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs ReserveCopySpace.machine (seq BinaryReverseCopy.machine finishMachine) _ _ _
    (ReserveCopySpace.reserveTime (pair bound count).length suffix.length) i .accept
    (ReserveCopySpace.reserve_exact_explicit (pair bound count) suffix leftFrame) ht
  have hp := pack_exact bound count suffix leftFrame
  rw [PrefixCode.parseNat_reconstruct input count suffix hparse] at hp
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs packMachine tailMachine _ _ _ (2 * (bound + count) + 4) j .accept hp hu
  simp only [pair_length] at hi hj
  exact ⟨k, by unfold prepareTime; omega, hv⟩

theorem prepare_time_bound (bound count suffixSize : Nat) :
    prepareTime bound count suffixSize ≤ 4 * (bound + count + suffixSize + 5) * (bound + count + suffixSize + 5) := by
  let size := bound + count + suffixSize + 1
  have hr := Nat.mul_le_mul_right (2 * size + 6) (show bound + count + 1 ≤ size by omega)
  have hc := Nat.mul_le_mul (show bound + count + 1 ≤ size by omega)
    (show 2 * (bound + count + 1) + 5 ≤ 2 * size + 5 by omega)
  have hb : prepareTime bound count suffixSize ≤ size * (2 * size + 6) + size * (2 * size + 5) + 9 * size + 18 := by
    unfold prepareTime ReserveCopySpace.reserveTime
    have heq : bound + count + 1 + suffixSize = size := by omega
    rw [heq]
    omega
  have heq : bound + count + suffixSize + 5 = size + 4 := by omega
  rw [heq]
  refine Nat.le_trans hb ?_
  simp only [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
  rw [Nat.mul_comm size 2]
  simp only [Nat.mul_assoc]
  omega

theorem run (bound : Nat) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 4 * (bound + input.length + 5) * (bound + input.length + 5) ∧
      steps machine ⟨.running machine.start, inputTape bound input leftFrame⟩ k =
        ⟨.halted (if (PrefixCode.parseNat input).isSome then .accept else .reject), resultTape bound input leftFrame⟩ := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      obtain ⟨k, hk, ht⟩ := seq_bounded_reject packMachine tailMachine _ _ (bound + input.length + 2)
        (pack_reject bound input leftFrame hp)
      refine ⟨k, ?_, by simpa only [resultTape, hp] using ht⟩
      have hm := Nat.mul_le_mul_left (4 * (bound + input.length + 5)) (show 1 ≤ bound + input.length + 5 by omega)
      simp only [Nat.mul_one] at hm
      omega
  | some parsed =>
      obtain ⟨count, suffix⟩ := parsed
      obtain ⟨k, hk, ht⟩ := parsed_run bound count input suffix leftFrame hp
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count suffix hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      have htime := prepare_time_bound bound count suffix.length
      have hm := Nat.mul_le_mul (show 4 * (bound + count + suffix.length + 5) ≤ 4 * (bound + input.length + 5) by omega)
        (show bound + count + suffix.length + 5 ≤ bound + input.length + 5 by omega)
      exact ⟨k, Nat.le_trans hk (Nat.le_trans htime hm), by simpa only [resultTape, hp] using ht⟩

theorem keepsFrames_outer (bound count : Nat) (leftFrame : List Symbol) (tape : Tape)
    (h : UnaryLookup.KeepsFrames (copyFrame bound count leftFrame) [] tape) :
    UnaryLookup.KeepsFrames leftFrame [] tape := by
  obtain ⟨before, after, hl, hr⟩ := h
  refine ⟨before ++ .mark :: ((pair bound count).map bitToSymbol).reverse, after, ?_, hr⟩
  simpa only [copyFrame, List.append_assoc, List.cons_append] using hl

theorem result_keepsFrames (bound : Nat) (input : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (resultTape bound input leftFrame) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      simp only [resultTape, hp]
      refine ⟨List.replicate input.length .one ++ .zero :: List.replicate bound .one, [], ?_, rfl⟩
      simp [rejectTape, fromRight, List.append_assoc]
  | some parsed =>
      obtain ⟨count, suffix⟩ := parsed
      simpa only [resultTape, hp] using keepsFrames_outer bound count leftFrame _
        (ValidatedFields.layout_keepsFrames 0 count bound 0 suffix (copyFrame bound count leftFrame) [])

end PNP.TM.CounterPrepare
