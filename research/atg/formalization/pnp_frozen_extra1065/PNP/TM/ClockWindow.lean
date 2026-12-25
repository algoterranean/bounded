import PNP.TM.TapeWindow
import PNP.TM.Transducer

/-!
# Allocate a simulation window from a unary clock

The prepared input is `older | mark | one^clock | mark | input | mark`,
with the head on the mark before the binary input and unused tape to its
right. The 16-state machine consumes the clock into left blank padding,
allocates matching right padding, removes the input delimiters, and returns
to the first input cell. `older` is preserved. This is a prepared-layout
constructor; rearranging the canonical parser's exit is a separate task.
-/

namespace PNP.TM.ClockWindow

open PNP.Strings SegmentScan

def machine : TM 16 where
  start := 11
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .blank => ⟨.running 1, .blank, .left⟩
    | 1, .one => ⟨.running 2, .blank, .right⟩
    | 1, .mark => ⟨.running 8, .mark, .right⟩
    | 2, .blank => ⟨.running 2, .blank, .right⟩
    | 2, .mark => ⟨.running 3, .mark, .right⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .right⟩
    | 3, .mark => ⟨.running 4, .mark, .right⟩
    | 4, .blank => ⟨.running 4, .blank, .right⟩
    | 4, .mark => ⟨.running 5, .blank, .right⟩
    | 5, .blank => ⟨.running 6, .mark, .left⟩
    | 6, .blank => ⟨.running 6, .blank, .left⟩
    | 6, .mark => ⟨.running 7, .mark, .left⟩
    | 7, .zero | 7, .one => ⟨.running 7, s, .left⟩
    | 7, .mark => ⟨.running 0, .mark, .stay⟩
    | 8, .blank => ⟨.running 8, .blank, .right⟩
    | 8, .mark => ⟨.running 9, .blank, .right⟩
    | 9, .zero | 9, .one => ⟨.running 9, s, .right⟩
    | 9, .mark => ⟨.running 10, .blank, .left⟩
    | 10, .zero | 10, .one => ⟨.running 10, s, .left⟩
    | 10, .blank => ⟨.halted .accept, .blank, .right⟩
    | 11, .mark => ⟨.running 12, .mark, .right⟩
    | 12, .zero | 12, .one => ⟨.running 12, s, .right⟩
    | 12, .mark => ⟨.running 13, .mark, .right⟩
    | 13, .blank => ⟨.running 14, .mark, .left⟩
    | 14, .mark => ⟨.running 15, .mark, .left⟩
    | 15, .zero | 15, .one => ⟨.running 15, s, .left⟩
    | 15, .mark => ⟨.running 0, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def inputTape (input : BitString) (clock : Nat) (older : List Symbol) : Tape :=
  fromRight (List.replicate clock .one ++ .mark :: older)
    (.mark :: (input.map bitToSymbol ++ [.mark]))

def layout (input : BitString) (remaining grown : Nat) (older : List Symbol) : Tape :=
  fromRight (List.replicate grown .blank ++ List.replicate remaining .one ++ .mark :: older)
    (.mark :: (input.map bitToSymbol ++ .mark :: (List.replicate grown .blank ++ [.mark])))

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem setup_exact (input : BitString) (clock : Nat) (older : List Symbol) :
    steps machine ⟨.running machine.start, inputTape input clock older⟩ (2 * input.length + 5) =
      ⟨.running 0, layout input clock 0 older⟩ := by
  let A := List.replicate clock Symbol.one ++ .mark :: older
  let W := input.map bitToSymbol
  have h0 := step_right machine 11 .mark .mark (.running 12) A (W ++ [.mark]) rfl
  have hf := scan_right machine 12 id W (.mark :: A) [.mark] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  have h1 : steps machine ⟨.running 12, fromRight (W.reverse ++ .mark :: A) [.mark]⟩ 3 =
      ⟨.running 15, fromLeft (W.reverse ++ .mark :: A) [.mark, .mark]⟩ := by
    cases W.reverse ++ .mark :: A <;> rfl
  have hb := scan_left machine 15 id W.reverse (.mark :: A) [.mark, .mark] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  have he : step machine ⟨.running 15, fromRight A (.mark :: (W ++ [.mark, .mark]))⟩ =
      ⟨.running 0, layout input clock 0 older⟩ := rfl
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, W] at hf hb
  have ht := chain (chain (chain (chain (j := 1) h0 hf) h1) hb) (k := 1) he
  have ht' : 1 + input.length + 3 + input.length + 1 = 2 * input.length + 5 := by omega
  rwa [ht'] at ht

theorem consume_exact (input : BitString) (remaining grown : Nat) (older : List Symbol) :
    steps machine ⟨.running 0, layout input (remaining + 1) grown older⟩
      (4 * grown + 2 * input.length + 9) =
      ⟨.running 0, layout input remaining (grown + 1) older⟩ := by
  let A := List.replicate remaining Symbol.one ++ .mark :: older
  let G := List.replicate grown Symbol.blank
  let W := input.map bitToSymbol
  let R := .mark :: (W ++ .mark :: (G ++ [.mark]))
  have h0 : step machine ⟨.running 0, layout input (remaining + 1) grown older⟩ =
      ⟨.running 1, fromLeft (G ++ .one :: A) R⟩ := by
    simpa only [layout, List.replicate_succ, List.append_assoc, List.cons_append] using
      step_left machine 0 .mark .mark (.running 1) (G ++ .one :: A) R.tail rfl
  have h1 := scan_left machine 1 id G (.one :: A) R (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h2 := step_right machine 1 .one .blank (.running 2) A (G ++ R) rfl
  have h3 := scan_right machine 2 id G (.blank :: A) R (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  let B := G ++ .blank :: A
  have h4 := step_right machine 2 .mark .mark (.running 3) B (W ++ .mark :: (G ++ [.mark])) rfl
  have h5 := scan_right machine 3 id W (.mark :: B) (.mark :: (G ++ [.mark])) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  let C := W.reverse ++ .mark :: B
  have h6 := step_right machine 3 .mark .mark (.running 4) C (G ++ [.mark]) rfl
  have h7 := scan_right machine 4 id G (.mark :: C) [.mark] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h8 : steps machine ⟨.running 4, fromRight (G ++ .mark :: C) [.mark]⟩ 2 =
      ⟨.running 6, fromLeft (.blank :: (G ++ .mark :: C)) [.mark]⟩ := rfl
  have h9 := scan_left machine 6 id (List.replicate (grown + 1) .blank) (.mark :: C) [.mark] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h10 := step_fromLeft machine 6 .mark .mark (.running 7) C
    (List.replicate (grown + 1) .blank ++ [.mark]) rfl
  have h11 := scan_left machine 7 id W.reverse (.mark :: B)
    (.mark :: (List.replicate (grown + 1) .blank ++ [.mark])) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  have he : step machine ⟨.running 7, fromRight B
      (.mark :: (W ++ .mark :: (List.replicate (grown + 1) .blank ++ [.mark])))⟩ =
      ⟨.running 0, layout input remaining (grown + 1) older⟩ := by
    change Config.mk (.running 0) _ = _
    simp only [layout, List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append, B, G, A, W]
    rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, G] at h1 h3 h7 h9
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, W] at h5 h11
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (chain (chain
    (chain (chain (j := 1) h0 h1) (k := 1) h2) h3) (k := 1) h4) h5) (k := 1) h6) h7) h8) h9)
      (k := 1) h10) h11) (k := 1) he
  have htime : 1 + grown + 1 + grown + 1 + input.length + 1 + grown + 2 + (grown + 1) + 1 +
      input.length + 1 = 4 * grown + 2 * input.length + 9 := by omega
  rwa [htime] at ht

theorem finish_exact (input : BitString) (grown : Nat) (older : List Symbol) :
    steps machine ⟨.running 0, layout input 0 grown older⟩ (2 * grown + 2 * input.length + 5) =
      ⟨.halted .accept, TapeWindow.tape input grown older []⟩ := by
  let G := List.replicate grown Symbol.blank
  let W := input.map bitToSymbol
  let R := .mark :: (W ++ .mark :: (G ++ [.mark]))
  have h0 : step machine ⟨.running 0, layout input 0 grown older⟩ =
      ⟨.running 1, fromLeft (G ++ .mark :: older) R⟩ := by
    simpa only [layout, List.replicate_zero, List.append_nil, List.nil_append] using
      step_left machine 0 .mark .mark (.running 1) (G ++ .mark :: older) R.tail rfl
  have h1 := scan_left machine 1 id G (.mark :: older) R (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h2 := step_right machine 1 .mark .mark (.running 8) older (G ++ R) rfl
  have h3 := scan_right machine 8 id G (.mark :: older) R (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h4 := step_right machine 8 .mark .blank (.running 9) (G ++ .mark :: older)
    (W ++ .mark :: (G ++ [.mark])) rfl
  let B := .blank :: (G ++ .mark :: older)
  have h5 := scan_right machine 9 id W B (.mark :: (G ++ [.mark])) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  have h6 := step_left machine 9 .mark .blank (.running 10) (W.reverse ++ B) (G ++ [.mark]) rfl
  have h7 := scan_left machine 10 id W.reverse B (.blank :: (G ++ [.mark])) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  have he := step_right machine 10 .blank .blank (.halted .accept) (G ++ .mark :: older)
    (W ++ .blank :: (G ++ [.mark])) rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, G] at h1 h3
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, W] at h5 h7
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (j := 1) h0 h1)
    (k := 1) h2) h3) (k := 1) h4) h5) (k := 1) h6) h7) (k := 1) he
  have htime : 1 + grown + 1 + grown + 1 + input.length + 1 + input.length + 1 =
      2 * grown + 2 * input.length + 5 := by omega
  simpa only [htime, TapeWindow.tape, List.replicate_succ, List.cons_append, List.append_assoc, W, G] using ht

def loopTime (remaining grown length : Nat) : Nat :=
  remaining * (4 * grown + 2 * remaining + 2 * length + 9) + 2 * grown + 2 * length + 5

theorem loop_exact (input : BitString) (remaining grown : Nat) (older : List Symbol) :
    steps machine ⟨.running 0, layout input remaining grown older⟩ (loopTime remaining grown input.length) =
      ⟨.halted .accept, TapeWindow.tape input (grown + remaining) older []⟩ := by
  induction remaining generalizing grown with
  | zero => simpa only [loopTime, Nat.zero_mul, Nat.zero_add, Nat.add_zero] using finish_exact input grown older
  | succ remaining ih =>
    have ht := chain (consume_exact input remaining grown older) (ih (grown + 1))
    have htime : 4 * grown + 2 * input.length + 9 + loopTime remaining (grown + 1) input.length =
        loopTime (remaining + 1) grown input.length := by
      simp only [loopTime, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [htime] at ht
    simpa only [Nat.add_assoc, Nat.add_comm 1 remaining] using ht

def time (clock length : Nat) : Nat := clock * (2 * clock + 2 * length + 9) + 4 * length + 10

/-- The count includes allocation in the implicit blank area and the return
    to the original input head. No blank reserve is supplied. -/
theorem run_exact (input : BitString) (clock : Nat) (older : List Symbol) :
    steps machine ⟨.running machine.start, inputTape input clock older⟩ (time clock input.length) =
      ⟨.halted .accept, TapeWindow.tape input clock older []⟩ := by
  have ht := chain (setup_exact input clock older) (loop_exact input clock 0 older)
  have htime : 2 * input.length + 5 + loopTime clock 0 input.length = time clock input.length := by
    simp only [loopTime, time, Nat.mul_zero, Nat.zero_add]
    omega
  simpa only [htime, Nat.zero_add] using ht

theorem time_quadratic (clock length : Nat) : time clock length ≤ 16 * (clock + length + 2) ^ 2 := by
  let N := clock + length + 2
  have hN : 2 ≤ N := by omega
  have hprod := Nat.mul_le_mul (show clock ≤ N by omega)
    (show 2 * clock + 2 * length + 9 ≤ 5 * N by omega)
  have hsq := Nat.mul_le_mul_left N (show 1 ≤ N by omega)
  simp only [Nat.mul_one] at hsq
  have hlinear : 4 * length + 10 ≤ 5 * N := by omega
  have htime : time clock length ≤ 5 * (N * N) + 5 * N := by
    simp only [Nat.mul_left_comm N 5] at hprod
    unfold time
    omega
  change time clock length ≤ 16 * N ^ 2
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  omega

theorem output_span (input : BitString) (clock : Nat) (older : List Symbol) :
    tapeSpan (TapeWindow.tape input clock older []) = 2 * clock + input.length + older.length + 4 := by
  cases input <;> simp [TapeWindow.tape, List.replicate_succ, fromRight, tapeSpan] <;> omega

theorem preserves_older (input : BitString) (clock : Nat) (older : List Symbol) :
    (TapeWindow.tape input clock older []).left = List.replicate (clock + 1) .blank ++ .mark :: older := by
  cases input <;> rfl

theorem output (input : BitString) (clock : Nat) (older : List Symbol) :
    readOutput (TapeWindow.tape input clock older []) = some input := by
  have heq : (TapeWindow.tape input clock older []).head ::
      (TapeWindow.tape input clock older []).right = input.map bitToSymbol ++
        .blank :: (List.replicate clock .blank ++ [.mark]) := by
    cases input <;> simp [TapeWindow.tape, List.replicate_succ, fromRight]
  rw [readOutput, heq]
  exact readBits_map_blank input _

end PNP.TM.ClockWindow
