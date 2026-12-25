import PNP.TM.UnaryBoundLoop

/-!
# Build the transition validity bound from the state-count header

Starting immediately after a left mark, this fixed 234-state machine reads
the actual unary header, retains its count, and constructs `12 * (n + 2)`
ones followed by a cursor and the unchanged binary suffix. No bound or scratch
region is supplied. The final head is at the new bound's first cell.

The constructor checks header syntax. A zero state count is allowed here;
the enclosing machine parser must still require a valid start state and the
correct row count. Preparing the item counter for a selected list remains a
separate operation.
-/

namespace PNP.TM.StateBound

open PNP.Strings SegmentScan

def inputTape (input : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame) (input.map bitToSymbol ++ [.blank])

def headerMachine : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .one => ⟨.running 0, .one, .right⟩
    | .zero => ⟨.halted .accept, .mark, .right⟩
    | s => ⟨.halted .reject, s, .stay⟩

def returnMachine : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .one => ⟨.running 1, .one, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .one => ⟨.running 2, .one, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def growTwentyFour : TM 145 := Repeat.machine UnaryGrow.machine 24
def seedTail : TM 154 := seq UnaryGrow.insertMachine (seq growTwentyFour returnMachine)
def seedMachine : TM 155 := seq headerMachine seedTail
def machine : TM 234 := seq seedMachine UnaryBoundLoop.machine

def sourceFrame (count : Nat) (leftFrame : List Symbol) : List Symbol :=
  List.replicate count .one ++ .mark :: leftFrame

def outputTape (count : Nat) (suffix : BitString) (leftFrame : List Symbol) : Tape :=
  UnaryBoundLoop.outputTape count (12 * (count + 2)) suffix leftFrame

def rejectTape (input : BitString) (leftFrame : List Symbol) : Tape :=
  fromRight (List.replicate input.length .one ++ .mark :: leftFrame) [.blank]

def resultTape (input : BitString) (leftFrame : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => rejectTape input leftFrame
  | some (count, suffix) => outputTape count suffix leftFrame

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem header_exact (count : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    steps headerMachine ⟨.running headerMachine.start, inputTape (PrefixCode.encodeNat count ++ suffix) leftFrame⟩
      (count + 1) =
      ⟨.halted .accept, fromRight (.mark :: sourceFrame count leftFrame) (suffix.map bitToSymbol ++ [.blank])⟩ := by
  have hs := scan_right headerMachine 0 id (List.replicate count .one) (.mark :: leftFrame)
    (.zero :: (suffix.map bitToSymbol ++ [.blank])) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hs
  have hz := step_right headerMachine 0 .zero .mark (.halted .accept)
    (sourceFrame count leftFrame) (suffix.map bitToSymbol ++ [.blank]) rfl
  have ht := chain hs (k := 1) hz
  simpa [inputTape, sourceFrame, PrefixCode.encodeNat, bitToSymbol, List.append_assoc] using ht

theorem header_reject (input : BitString) (leftFrame : List Symbol)
    (h : PrefixCode.parseNat input = none) :
    steps headerMachine ⟨.running headerMachine.start, inputTape input leftFrame⟩
      (input.length + 1) = ⟨.halted .reject, rejectTape input leftFrame⟩ := by
  have hs := scan_right headerMachine 0 id (List.replicate input.length .one) (.mark :: leftFrame)
    [.blank] (by intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hs
  have halt : steps headerMachine ⟨.running 0, rejectTape input leftFrame⟩ 1 =
      ⟨.halted .reject, rejectTape input leftFrame⟩ := by rfl
  have hbits := congrArg (List.map bitToSymbol) ((PrefixCode.parseNat_none_iff input).mp h)
  simp only [List.map_replicate, bitToSymbol] at hbits
  have ht := chain hs halt
  simpa only [inputTape, hbits] using ht

/-- Return past the freshly created bound and retained source header. -/
theorem return_exact (count bound : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    steps returnMachine ⟨.running returnMachine.start,
      UnaryGrow.cursorTape bound suffix (.mark :: sourceFrame count leftFrame)⟩ (bound + count + 3) =
      ⟨.halted .accept, UnaryBoundLoop.layout 0 count bound suffix leftFrame⟩ := by
  let tail := .mark :: (suffix.map bitToSymbol ++ [Symbol.blank])
  have hc := step_left returnMachine 0 .mark .mark (.running 1)
    (List.replicate bound .one ++ .mark :: sourceFrame count leftFrame) (suffix.map bitToSymbol ++ [.blank]) rfl
  have hb := scan_left returnMachine 1 id (List.replicate bound .one)
    (.mark :: sourceFrame count leftFrame) tail (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hm := step_fromLeft returnMachine 1 .mark .mark (.running 2)
    (sourceFrame count leftFrame) (List.replicate bound .one ++ tail) rfl
  have hn := scan_left returnMachine 2 id (List.replicate count .one) (.mark :: leftFrame)
    (.mark :: (List.replicate bound .one ++ tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have he := step_right returnMachine 2 .mark .mark (.halted .accept) leftFrame
    (List.replicate count .one ++ .mark :: (List.replicate bound .one ++ tail)) rfl
  have hf := chain (j := 1) hc hb
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hf hn
  have ht := chain (chain (chain hf (k := 1) hm) hn) (k := 1) he
  have htime : 1 + bound + 1 + count + 1 = bound + count + 3 := by omega
  rw [htime] at ht
  simpa [UnaryGrow.cursorTape, UnaryBoundLoop.layout, sourceFrame, tail] using ht

/-- Install a cursor, add the constant 24, and return to the source count. -/
theorem seed_run (count : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 2 * count + 50 * suffix.length + 128 ∧
      steps seedMachine ⟨.running seedMachine.start, inputTape (PrefixCode.encodeNat count ++ suffix) leftFrame⟩ k =
        ⟨.halted .accept, UnaryBoundLoop.layout 0 count 24 suffix leftFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := UnaryGrow.repeat_run 24 0 suffix (.mark :: sourceFrame count leftFrame)
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs growTwentyFour returnMachine _ _ _ i (24 + count + 3) .accept
    ht (return_exact count 24 suffix leftFrame)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs UnaryGrow.insertMachine (seq growTwentyFour returnMachine) _ _ _
    (2 * suffix.length + 3) j .accept (UnaryGrow.insert_run suffix (.mark :: sourceFrame count leftFrame)) hu
  obtain ⟨t, htBound, hw⟩ := seq_bounded_runs headerMachine seedTail _ _ _ (count + 1) k .accept
    (header_exact count suffix leftFrame) hv
  exact ⟨t, by omega, hw⟩

theorem parsed_run (input suffix : BitString) (count : Nat) (leftFrame : List Symbol)
    (hparse : PrefixCode.parseNat input = some (count, suffix)) :
    ∃ k, k ≤ count * (26 * (count + suffix.length + 5)) + 2 * count + 50 * suffix.length + 129 ∧
      steps machine ⟨.running machine.start, inputTape input leftFrame⟩ k =
        ⟨.halted .accept, outputTape count suffix leftFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := seed_run count suffix leftFrame
  rw [PrefixCode.parseNat_reconstruct input count suffix hparse] at ht
  obtain ⟨j, hj, hu⟩ := UnaryBoundLoop.loop_run 0 count 24 suffix leftFrame
    (26 * (count + suffix.length + 5)) (by omega)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs seedMachine UnaryBoundLoop.machine _ _ _ i j .accept ht hu
  refine ⟨k, by omega, ?_⟩
  simpa [outputTape, Nat.mul_add, Nat.add_comm] using hv

theorem reject_run (input : BitString) (leftFrame : List Symbol)
    (h : PrefixCode.parseNat input = none) :
    ∃ k, k ≤ input.length + 1 ∧
      steps machine ⟨.running machine.start, inputTape input leftFrame⟩ k =
        ⟨.halted .reject, rejectTape input leftFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := seq_bounded_reject headerMachine seedTail _ _ (input.length + 1) (header_reject input leftFrame h)
  obtain ⟨k, hk, hu⟩ := seq_bounded_reject seedMachine UnaryBoundLoop.machine _ _ i ht
  exact ⟨k, Nat.le_trans hk hi, hu⟩

theorem construction_time_bound (count suffixSize inputSize : Nat) (h : count + 1 + suffixSize = inputSize) :
    count * (26 * (count + suffixSize + 5)) + 2 * count + 50 * suffixSize + 129 ≤
      26 * (inputSize + 5) * (inputSize + 5) := by
  have hm := Nat.mul_le_mul (show count ≤ inputSize by omega)
    (show 26 * (count + suffixSize + 5) ≤ 26 * (inputSize + 5) by omega)
  have hl : 2 * count + 50 * suffixSize ≤ 50 * inputSize := by omega
  have hb := Nat.add_le_add hm hl
  simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] at hb ⊢
  rw [Nat.mul_comm inputSize 26] at hb
  omega

/-- Total quadratic construction, including rejection of missing headers. -/
theorem run (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 26 * (input.length + 5) * (input.length + 5) ∧
      steps machine ⟨.running machine.start, inputTape input leftFrame⟩ k =
        ⟨.halted (if (PrefixCode.parseNat input).isSome then .accept else .reject), resultTape input leftFrame⟩ := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      obtain ⟨k, hk, ht⟩ := reject_run input leftFrame hp
      refine ⟨k, ?_, by simpa only [resultTape, hp] using ht⟩
      have hm := Nat.mul_le_mul_left (26 * (input.length + 5)) (show 1 ≤ input.length + 5 by omega)
      simp only [Nat.mul_one] at hm
      omega
  | some parsed =>
      obtain ⟨count, suffix⟩ := parsed
      obtain ⟨k, hk, ht⟩ := parsed_run input suffix count leftFrame hp
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count suffix hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      exact ⟨k, Nat.le_trans hk (construction_time_bound count suffix.length input.length hlen),
        by simpa only [resultTape, hp] using ht⟩

theorem output_keepsFrames (count : Nat) (suffix : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (outputTape count suffix leftFrame) := by
  have hf := BoundedUnary.layout_keepsFrames 0 (12 * (count + 2)) 0 suffix (sourceFrame count leftFrame) []
  obtain ⟨before, after, hl, hr⟩ := hf
  refine ⟨before ++ .mark :: List.replicate count .one, after, ?_, hr⟩
  simpa only [outputTape, UnaryBoundLoop.outputTape, sourceFrame, List.append_assoc, List.cons_append] using hl

theorem result_keepsFrames (input : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (resultTape input leftFrame) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      simp only [resultTape, hp]
      exact ⟨List.replicate input.length .one, [], by rfl, by rfl⟩
  | some parsed =>
      obtain ⟨count, suffix⟩ := parsed
      simpa only [resultTape, hp] using output_keepsFrames count suffix leftFrame

theorem accepts_iff (input : BitString) (leftFrame : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start, inputTape input leftFrame⟩ k).state = .halted .accept) ↔
      (PrefixCode.parseNat input).isSome = true := by
  obtain ⟨k, _, ht⟩ := run input leftFrame
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : (PrefixCode.parseNat input).isSome = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

end PNP.TM.StateBound
