import PNP.TM.ClockInputCopy
import PNP.TM.SavedInputReturn
import PNP.TM.ReserveCopySpace

/-!
# Initialize a simulation window from the complete parser's saved input

The 85-state machine starts on `SavedInputReturn.outputTape`. It copies the
retained unary clock, carries the binary input across the gap and both clock
fields, and feeds the actual `ClockWindow` constructor. Its final frame
contains the original saved input and a retained clock. All allocation,
copying, return travel, and window preparation are included in the bound.
-/

namespace PNP.TM.SavedWindow

open PNP.Strings SegmentScan

def clockFrame (input : BitString) (older : List Symbol) : List Symbol :=
  List.replicate input.length .blank ++ .mark :: ((input.map bitToSymbol).reverse ++ .mark :: older)

def enterMachine : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero | 0, .one => ⟨.running 0, s, .right⟩
    | 0, .blank => ⟨.running 1, .mark, .right⟩
    | 1, .blank => ⟨.running 1, .blank, .right⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem enter_exact (input : BitString) (clock : Nat) (older : List Symbol) :
    steps enterMachine ⟨.running enterMachine.start, SavedInputReturn.outputTape input clock older⟩
      (2 * input.length + 2) =
      ⟨.halted .accept, ReserveCopySpace.explicitInputTape (List.replicate clock true) [] (clockFrame input older)⟩ := by
  let G := List.replicate input.length Symbol.blank
  let W := input.map bitToSymbol
  let R := .mark :: (List.replicate clock Symbol.one ++ [.mark, .blank])
  have h0 := scan_right enterMachine 0 id W (.mark :: older) (.blank :: (G ++ R)) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  have h1 := step_right enterMachine 0 .blank .mark (.running 1) (W.reverse ++ .mark :: older) (G ++ R) rfl
  have h2 := scan_right enterMachine 1 id G (.mark :: (W.reverse ++ .mark :: older)) R (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h3 := step_right enterMachine 1 .mark .mark (.halted .accept)
    (G ++ .mark :: (W.reverse ++ .mark :: older)) (List.replicate clock .one ++ [.mark, .blank]) rfl
  simp only [List.map_id] at h0
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, G] at h2
  have ht := chain (chain (chain h0 (k := 1) h1) h2) (k := 1) h3
  have htime : W.length + 1 + input.length + 1 = 2 * input.length + 2 := by simp [W]; omega
  simpa only [htime, SavedInputReturn.outputTape, ReserveCopySpace.explicitInputTape, clockFrame,
    List.map_replicate, bitToSymbol, List.map_nil, List.nil_append, W, G, R] using ht

def returnMachine : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 0, .one, .right⟩
    | 0, .blank => ⟨.running 1, .mark, .left⟩
    | 1, .one => ⟨.running 1, .one, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .one => ⟨.running 2, .one, .left⟩
    | 2, .mark => ⟨.running 3, .mark, .left⟩
    | 3, .blank => ⟨.running 3, .blank, .left⟩
    | 3, .mark => ⟨.running 4, .mark, .left⟩
    | 4, .zero | 4, .one => ⟨.running 4, s, .left⟩
    | 4, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem return_exact (input : BitString) (clock : Nat) (older : List Symbol) :
    steps returnMachine ⟨.running returnMachine.start,
      BinaryCopy.copiedTape (List.replicate clock true) 1 (.mark :: clockFrame input older) []⟩
      (3 * clock + 2 * input.length + 5) =
      ⟨.halted .accept, ClockInputCopy.layout [] input input.length clock clock older⟩ := by
  let G := List.replicate input.length Symbol.blank
  let W := input.map bitToSymbol
  let C := List.replicate clock Symbol.one
  let A := .mark :: (C ++ .mark :: (G ++ .mark :: (W.reverse ++ .mark :: older)))
  have h0 := scan_right returnMachine 0 id C A [.blank] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h1 := step_left returnMachine 0 .blank .mark (.running 1) (C ++ A) [] rfl
  have h2 := scan_left returnMachine 1 id C A [.mark] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h3 := step_fromLeft returnMachine 1 .mark .mark (.running 2)
    (C ++ .mark :: (G ++ .mark :: (W.reverse ++ .mark :: older))) (C ++ [.mark]) rfl
  have h4 := scan_left returnMachine 2 id C (.mark :: (G ++ .mark :: (W.reverse ++ .mark :: older)))
    (.mark :: (C ++ [.mark])) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h5 := step_fromLeft returnMachine 2 .mark .mark (.running 3)
    (G ++ .mark :: (W.reverse ++ .mark :: older)) (C ++ .mark :: (C ++ [.mark])) rfl
  have h6 := scan_left returnMachine 3 id G (.mark :: (W.reverse ++ .mark :: older))
    (.mark :: (C ++ .mark :: (C ++ [.mark]))) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h7 := step_fromLeft returnMachine 3 .mark .mark (.running 4) (W.reverse ++ .mark :: older)
    (G ++ .mark :: (C ++ .mark :: (C ++ [.mark]))) rfl
  have h8 := scan_left returnMachine 4 id W.reverse (.mark :: older)
    (.mark :: (G ++ .mark :: (C ++ .mark :: (C ++ [.mark])))) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  have h9 := step_right returnMachine 4 .mark .mark (.halted .accept) older
    (W ++ .mark :: (G ++ .mark :: (C ++ .mark :: (C ++ [.mark])))) rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, C, G] at h0 h2 h4 h6
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, W] at h8
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (chain h0 (k := 1) h1)
    h2) (k := 1) h3) h4) (k := 1) h5) h6) (k := 1) h7) h8) (k := 1) h9
  have htime : clock + 1 + clock + 1 + clock + 1 + input.length + 1 + input.length + 1 =
      3 * clock + 2 * input.length + 5 := by omega
  simpa only [htime, BinaryCopy.copiedTape, clockFrame, ClockInputCopy.layout, ClockInputCopy.bridge,
    List.map_replicate, bitToSymbol, List.reverse_replicate, List.replicate_one, List.append_nil,
    List.map_nil, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append, W, C, G, A] using ht

def copyClockMachine : TM 38 := seq enterMachine ReserveCopySpace.copyMachine
def prepareMachine : TM 43 := seq copyClockMachine returnMachine

def prepareTime (length clock : Nat) : Nat := 4 * clock * clock + 17 * clock + 4 * length + 17

theorem prepare_run (input : BitString) (clock : Nat) (older : List Symbol) :
    ∃ k, k ≤ prepareTime input.length clock ∧
      steps prepareMachine ⟨.running prepareMachine.start, SavedInputReturn.outputTape input clock older⟩ k =
        ⟨.halted .accept, ClockInputCopy.layout [] input input.length clock clock older⟩ := by
  obtain ⟨i, hi, ht⟩ := ReserveCopySpace.reserve_copy_run_explicit (List.replicate clock true) [] (clockFrame input older)
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs enterMachine ReserveCopySpace.copyMachine _ _ _ (2 * input.length + 2) i
    .accept (enter_exact input clock older) ht
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs copyClockMachine returnMachine _ _ _ j (3 * clock + 2 * input.length + 5)
    .accept hu (return_exact input clock older)
  refine ⟨k, ?_, hv⟩
  simp only [List.length_replicate, List.length_nil, ReserveCopySpace.reserveTime, Nat.add_zero,
    Nat.mul_add, Nat.mul_zero, Nat.mul_left_comm clock 2] at hi
  simp only [prepareTime, Nat.mul_assoc]
  omega

def transportMachine : TM 69 := seq prepareMachine ClockInputCopy.machine
def machine : TM 85 := seq transportMachine ClockWindow.machine

def frame (input : BitString) (clock : Nat) (older : List Symbol) : List Symbol :=
  ClockInputCopy.olderFrame input input.length clock older

def time (length clock : Nat) : Nat :=
  prepareTime length clock + ClockInputCopy.time length length clock clock + ClockWindow.time clock length

theorem run (input : BitString) (clock : Nat) (older : List Symbol) :
    ∃ k, k ≤ time input.length clock ∧
      steps machine ⟨.running machine.start, SavedInputReturn.outputTape input clock older⟩ k =
        ⟨.halted .accept, TapeWindow.tape input clock (frame input clock older) []⟩ := by
  obtain ⟨i, hi, ht⟩ := prepare_run input clock older
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs prepareMachine ClockInputCopy.machine _ _ _ i
    (ClockInputCopy.time input.length input.length clock clock) .accept ht
    (ClockInputCopy.run_exact input input.length clock clock older)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs transportMachine ClockWindow.machine _ _ _ j
    (ClockWindow.time clock input.length) .accept hu (ClockWindow.run_exact input clock (frame input clock older))
  exact ⟨k, by unfold time; omega, hv⟩

theorem time_eq (length clock : Nat) :
    time length clock = 6 * clock * clock + 6 * clock * length + 4 * length * length +
      28 * clock + 20 * length + 33 := by
  simp only [time, prepareTime, ClockInputCopy.time, ClockWindow.time, Nat.mul_add, Nat.add_mul,
    Nat.mul_left_comm, Nat.mul_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem time_quadratic (length clock : Nat) : time length clock ≤ 64 * (length + clock + 2) ^ 2 := by
  let N := length + clock + 2
  have hl : length ≤ N := by omega
  have hc : clock ≤ N := by omega
  have hcc := Nat.mul_le_mul hc hc
  have hcl := Nat.mul_le_mul hc hl
  have hll := Nat.mul_le_mul hl hl
  have hs := Nat.mul_le_mul_left N (show 1 ≤ N by omega)
  have ht : 28 * clock + 20 * length + 33 ≤ 28 * N := by omega
  rw [time_eq]
  change _ ≤ 64 * N ^ 2
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc, Nat.mul_one] at *
  omega

theorem frame_length (input : BitString) (clock : Nat) (older : List Symbol) :
    (frame input clock older).length = clock + 2 * input.length + older.length + 3 := by
  simp [frame, ClockInputCopy.olderFrame]
  omega

theorem output_span (input : BitString) (clock : Nat) (older : List Symbol) :
    tapeSpan (TapeWindow.tape input clock (frame input clock older) []) =
      3 * clock + 3 * input.length + older.length + 7 := by
  rw [ClockWindow.output_span, frame_length]
  omega

theorem retained_clock (input : BitString) (clock : Nat) (older : List Symbol) :
    (TapeWindow.tape input clock (frame input clock older) []).left =
      List.replicate (clock + 1) .blank ++ .mark ::
        (List.replicate clock .one ++ .mark :: clockFrame input older) := by
  rw [ClockWindow.preserves_older]
  rfl

theorem preserves_older (input : BitString) (clock : Nat) (older : List Symbol) :
    ∃ before, (TapeWindow.tape input clock (frame input clock older) []).left = before ++ .mark :: older := by
  refine ⟨List.replicate (clock + 1) .blank ++ .mark ::
    (List.replicate clock .one ++ .mark :: (List.replicate input.length .blank ++
      .mark :: (input.map bitToSymbol).reverse)), ?_⟩
  rw [retained_clock]
  simp only [clockFrame, List.append_assoc, List.cons_append]

end PNP.TM.SavedWindow
