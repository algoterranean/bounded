import PNP.TM.ClockCopies
import PNP.TM.RegisterInputCopy
import PNP.TM.PositionRegister

/-!
# Initialize an indexed simulation window from the parser's saved input

The 183-state adapter creates four clock fields, grows the position field,
converts its spare capacity to zeros, transports the input, and allocates the
simulation window. The final head is the position register's right anchor.
The replay clock, saved input, and older frame are preserved independently.
-/

namespace PNP.TM.RegisteredWindow

open PNP.Strings SegmentScan

def beforeIndex (input : BitString) (clock : Nat) (older : List Symbol) : List Symbol :=
  ClockCopies.frame (List.replicate clock true)
    (ClockCopies.frame (List.replicate clock true) (SavedWindow.clockFrame input older))

def returnMachine : TM 8 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .blank => ⟨.running 2, .mark, .left⟩
    | 2, .one => ⟨.running 2, .one, .left⟩
    | 2, .mark => ⟨.running 3, .mark, .left⟩
    | 3, .one => ⟨.running 3, .one, .left⟩
    | 3, .mark => ⟨.running 4, .mark, .left⟩
    | 4, .one => ⟨.running 4, .zero, .left⟩
    | 4, .mark => ⟨.running 5, .mark, .left⟩
    | 5, .one => ⟨.running 5, .one, .left⟩
    | 5, .mark => ⟨.running 6, .mark, .left⟩
    | 6, .blank => ⟨.running 6, .blank, .left⟩
    | 6, .mark => ⟨.running 7, .mark, .left⟩
    | 7, .zero | 7, .one => ⟨.running 7, s, .left⟩
    | 7, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem return_exact (input : BitString) (clock : Nat) (older : List Symbol) :
    steps returnMachine ⟨.running 0,
      UnaryGrow.cursorTape (clock + 1) (List.replicate clock true) (.mark :: beforeIndex input clock older)⟩
      (5 * clock + 2 * input.length + 9) =
      ⟨.halted .accept, RegisterInputCopy.layout [] input input.length clock clock (clock + 1) clock older⟩ := by
  let W := input.map bitToSymbol
  let G := List.replicate input.length Symbol.blank
  let C := List.replicate clock Symbol.one
  let I := List.replicate (clock + 1) Symbol.one
  let Z := List.replicate clock Symbol.zero
  let A := W.reverse ++ .mark :: older
  let F := C ++ .mark :: (G ++ .mark :: A)
  let B := C ++ .mark :: F
  have h0 := step_right returnMachine 0 .mark .mark (.running 1) (I ++ .mark :: B) (C ++ [.blank]) rfl
  have h1 := scan_right returnMachine 1 id C (.mark :: (I ++ .mark :: B)) [.blank] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h2 := step_left returnMachine 1 .blank .mark (.running 2) (C ++ .mark :: (I ++ .mark :: B)) [] rfl
  have h3 := UnaryFieldScan.left returnMachine 2 3 .one .one clock (I ++ .mark :: B) [.mark] rfl rfl
  have h4 := UnaryFieldScan.left returnMachine 3 4 .one .one (clock + 1) B (.mark :: (C ++ [.mark])) rfl rfl
  have h5 := UnaryFieldScan.left returnMachine 4 5 .one .zero clock F (.mark :: (I ++ .mark :: (C ++ [.mark]))) rfl rfl
  have h6 := UnaryFieldScan.left returnMachine 5 6 .one .one clock (G ++ .mark :: A)
    (.mark :: (Z ++ .mark :: (I ++ .mark :: (C ++ [.mark])))) rfl rfl
  have h7 := UnaryFieldScan.left returnMachine 6 7 .blank .blank input.length A
    (.mark :: (C ++ .mark :: (Z ++ .mark :: (I ++ .mark :: (C ++ [.mark]))))) rfl rfl
  let R := .mark :: (G ++ .mark :: (C ++ .mark :: (Z ++ .mark :: (I ++ .mark :: (C ++ [.mark])))))
  have h8 := scan_left returnMachine 7 id W.reverse (.mark :: older) R (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  have h9 := step_right returnMachine 7 .mark .mark (.halted .accept) older (W ++ R) rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, C] at h1
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, W] at h8
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (chain (j := 1) h0 h1)
    (k := 1) h2) h3) h4) h5) h6) h7) h8) (k := 1) h9
  have htime : 1 + clock + 1 + (clock + 1) + (clock + 1 + 1) + (clock + 1) + (clock + 1) +
      (input.length + 1) + input.length + 1 = 5 * clock + 2 * input.length + 9 := by omega
  simpa only [htime, UnaryGrow.cursorTape, beforeIndex, ClockCopies.frame, SavedWindow.clockFrame,
    RegisterInputCopy.layout, RegisterInputCopy.bridge, List.map_replicate, List.reverse_replicate,
    List.map_nil, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append,
    bitToSymbol, W, G, C, I, Z, A, F, B, R] using ht

def grownMachine : TM 121 := seq ClockCopies.fourMachine ClockCopies.growMachine
def prepareMachine : TM 129 := seq grownMachine returnMachine
def prepareTime (length clock : Nat) : Nat := 12 * clock * clock + 53 * clock + 4 * length + 50

theorem prepare_run (input : BitString) (clock : Nat) (older : List Symbol) :
    ∃ k, k ≤ prepareTime input.length clock ∧
      steps prepareMachine ⟨.running prepareMachine.start, SavedInputReturn.outputTape input clock older⟩ k =
        ⟨.halted .accept, RegisterInputCopy.layout [] input input.length clock clock (clock + 1) clock older⟩ := by
  obtain ⟨i, hi, ht⟩ := ClockCopies.four_run input clock older
  obtain ⟨j, hj, hu⟩ := ClockCopies.grow_run clock (beforeIndex input clock older)
  obtain ⟨a, ha, hv⟩ := seq_bounded_runs ClockCopies.fourMachine ClockCopies.growMachine _ _ _ i j .accept ht hu
  obtain ⟨k, hk, hw⟩ := seq_bounded_runs grownMachine returnMachine _ _ _ a
    (5 * clock + 2 * input.length + 9) .accept hv (return_exact input clock older)
  exact ⟨k, by unfold prepareTime ClockCopies.fourTime at *; omega, hw⟩

def anchorMachine : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, s => ⟨.running 1, s, .left⟩
    | 1, .blank => ⟨.running 1, .blank, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def windowData (input : BitString) (clock : Nat) : List Symbol :=
  List.replicate (clock + 1) .blank ++ input.map bitToSymbol ++ List.replicate (clock + 1) .blank ++ [.mark]

theorem anchor_exact (input : BitString) (clock : Nat) (older : List Symbol) :
    steps anchorMachine ⟨.running 0, TapeWindow.tape input clock older []⟩ (clock + 3) =
      ⟨.halted .accept, fromRight older (.mark :: windowData input clock)⟩ := by
  let R := input.map bitToSymbol ++ List.replicate (clock + 1) .blank ++ [.mark]
  let G := List.replicate (clock + 1) Symbol.blank
  have h0 : step anchorMachine ⟨.running 0, TapeWindow.tape input clock older []⟩ =
      ⟨.running 1, fromLeft (G ++ .mark :: older) R⟩ := by cases input <;> rfl
  have h1 := scan_left anchorMachine 1 id G (.mark :: older) R (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h2 : step anchorMachine ⟨.running 1, fromRight older (.mark :: (G ++ R))⟩ =
      ⟨.halted .accept, fromRight older (.mark :: (G ++ R))⟩ := rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, G] at h1
  have ht := chain (chain (j := 1) h0 h1) (k := 1) h2
  have htime : 1 + (clock + 1) + 1 = clock + 3 := by omega
  simpa only [htime, windowData, List.append_assoc, G, R] using ht

def transportMachine : TM 165 := seq prepareMachine RegisterInputCopy.machine
def windowMachine : TM 181 := seq transportMachine ClockWindow.machine
def machine : TM 183 := seq windowMachine anchorMachine

def frame (input : BitString) (clock : Nat) (older : List Symbol) : List Symbol :=
  SavedWindow.frame input clock older

def outputTape (input : BitString) (clock : Nat) (older : List Symbol) : Tape :=
  PositionRegister.layout clock (clock + 1) (frame input clock older) (windowData input clock)

def time (length clock : Nat) : Nat := prepareTime length clock +
  RegisterInputCopy.time length length clock clock (clock + 1) clock + ClockWindow.time clock length + clock + 3

theorem run (input : BitString) (clock : Nat) (older : List Symbol) :
    ∃ k, k ≤ time input.length clock ∧
      steps machine ⟨.running machine.start, SavedInputReturn.outputTape input clock older⟩ k =
        ⟨.halted .accept, outputTape input clock older⟩ := by
  obtain ⟨i, hi, ht⟩ := prepare_run input clock older
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs prepareMachine RegisterInputCopy.machine _ _ _ i
    (RegisterInputCopy.time input.length input.length clock clock (clock + 1) clock) .accept ht
    (RegisterInputCopy.run_exact input input.length clock clock (clock + 1) clock older)
  let F := RegisterInputCopy.olderFrame input input.length clock clock (clock + 1) older
  obtain ⟨a, ha, hv⟩ := seq_bounded_runs transportMachine ClockWindow.machine _ _ _ j
    (ClockWindow.time clock input.length) .accept hu (ClockWindow.run_exact input clock F)
  obtain ⟨k, hk, hw⟩ := seq_bounded_runs windowMachine anchorMachine _ _ _ a (clock + 3) .accept hv
    (anchor_exact input clock F)
  refine ⟨k, by unfold time; omega, ?_⟩
  simpa only [outputTape, PositionRegister.layout_eq, PositionRegister.frame, frame, SavedWindow.frame,
    ClockInputCopy.olderFrame, RegisterInputCopy.olderFrame, F] using hw

theorem time_eq (length clock : Nat) :
    time length clock = 14 * clock * clock + 10 * clock * length + 4 * length * length +
      67 * clock + 26 * length + 72 := by
  simp only [time, prepareTime, RegisterInputCopy.time, ClockWindow.time, Nat.mul_add, Nat.add_mul,
    Nat.mul_left_comm, Nat.mul_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem time_quadratic (length clock : Nat) : time length clock ≤ 128 * (length + clock + 2) ^ 2 := by
  let N := length + clock + 2
  have hl : length ≤ N := by omega
  have hc : clock ≤ N := by omega
  have hcc := Nat.mul_le_mul hc hc
  have hcl := Nat.mul_le_mul hc hl
  have hll := Nat.mul_le_mul hl hl
  have hs := Nat.mul_le_mul_left N (show 1 ≤ N by omega)
  have ht : 67 * clock + 26 * length + 72 ≤ 67 * N := by omega
  rw [time_eq]
  change _ ≤ 128 * N ^ 2
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc, Nat.mul_one] at *
  omega

theorem output_span (input : BitString) (clock : Nat) (older : List Symbol) :
    tapeSpan (outputTape input clock older) = 5 * clock + 3 * input.length + older.length + 10 := by
  rw [outputTape, PositionRegister.layout_span]
  simp [frame, SavedWindow.frame_length, windowData]
  omega

theorem retained_clock (input : BitString) (clock : Nat) (older : List Symbol) :
    (outputTape input clock older).left = List.replicate (clock + 1) .one ++ .mark ::
      (List.replicate clock .zero ++ .mark :: (List.replicate clock .one ++
        .mark :: SavedWindow.clockFrame input older)) := by
  rw [outputTape, PositionRegister.layout_eq]
  rfl

theorem preserves_older (input : BitString) (clock : Nat) (older : List Symbol) :
    ∃ before, (outputTape input clock older).left = before ++ .mark :: older := by
  refine ⟨List.replicate (clock + 1) .one ++ .mark :: (List.replicate clock .zero ++
    .mark :: (List.replicate clock .one ++ .mark :: (List.replicate input.length .blank ++
      .mark :: (input.map bitToSymbol).reverse))), ?_⟩
  rw [retained_clock]
  simp only [SavedWindow.clockFrame, List.append_assoc, List.cons_append]

end PNP.TM.RegisteredWindow
