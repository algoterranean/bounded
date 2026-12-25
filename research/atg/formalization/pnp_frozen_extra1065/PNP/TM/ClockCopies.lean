import PNP.TM.SavedWindow
import PNP.TM.UnaryGrow

/-!
# Append clock copies and grow the adjacent position field

Closing a copied word's blank terminator prepares it as a new source for the
existing allocator/copier. Two such calls extend two clocks to four without
supplied scratch. A final unary grow adds the position field's extra cell
while its following clock still has a blank terminator.
-/

namespace PNP.TM.ClockCopies

open PNP.Strings SegmentScan

def inputTape (word : BitString) (older : List Symbol) : Tape :=
  fromRight (.mark :: older) (word.map bitToSymbol ++ [.blank])

def frame (word : BitString) (older : List Symbol) : List Symbol :=
  (word.map bitToSymbol).reverse ++ .mark :: older

theorem copied_eq (word : BitString) (older : List Symbol) :
    BinaryCopy.copiedTape word 1 (.mark :: older) [] = inputTape word (frame word older) := by
  simp only [BinaryCopy.copiedTape, inputTape, frame, List.replicate_one, List.append_nil]

def closeMachine : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero | 0, .one => ⟨.running 0, s, .right⟩
    | 0, .blank => ⟨.running 1, .mark, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem close_exact (word : BitString) (older : List Symbol) :
    steps closeMachine ⟨.running 0, inputTape word older⟩ (2 * word.length + 2) =
      ⟨.halted .accept, ReserveCopySpace.inputTape word [] older⟩ := by
  let W := word.map bitToSymbol
  have h0 := scan_right closeMachine 0 id W (.mark :: older) [.blank] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  have h1 := step_left closeMachine 0 .blank .mark (.running 1) (W.reverse ++ .mark :: older) [] rfl
  have h2 := scan_left closeMachine 1 id W.reverse (.mark :: older) [.mark] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  have h3 := step_right closeMachine 1 .mark .mark (.halted .accept) older (W ++ [.mark]) rfl
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, W] at h0 h2
  have ht := chain (chain (chain h0 (k := 1) h1) h2) (k := 1) h3
  have htime : word.length + 1 + word.length + 1 = 2 * word.length + 2 := by omega
  simpa only [htime, inputTape, ReserveCopySpace.inputTape, List.map_nil, W] using ht

def appendMachine : TM 38 := seq closeMachine ReserveCopySpace.copyMachine
def appendTime (length : Nat) : Nat := 4 * length * length + 16 * length + 12

theorem append_run (word : BitString) (older : List Symbol) :
    ∃ k, k ≤ appendTime word.length ∧
      steps appendMachine ⟨.running appendMachine.start, inputTape word older⟩ k =
        ⟨.halted .accept, inputTape word (frame word older)⟩ := by
  obtain ⟨i, hi, ht⟩ := ReserveCopySpace.reserve_copy_run word [] older
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs closeMachine ReserveCopySpace.copyMachine _ _ _
    (2 * word.length + 2) i .accept (close_exact word older) ht
  simp only [List.map_nil, copied_eq] at hu
  refine ⟨k, ?_, hu⟩
  simp only [ReserveCopySpace.reserveTime, List.length_nil, Nat.add_zero,
    Nat.mul_add, Nat.mul_zero, Nat.mul_left_comm word.length 2] at hi
  unfold appendTime
  simp only [Nat.mul_assoc]
  omega

def twoMachine : TM 76 := seq appendMachine appendMachine

theorem two_run (word : BitString) (older : List Symbol) :
    ∃ k, k ≤ 2 * appendTime word.length ∧
      steps twoMachine ⟨.running twoMachine.start, inputTape word older⟩ k =
        ⟨.halted .accept, inputTape word (frame word (frame word older))⟩ := by
  obtain ⟨i, hi, ht⟩ := append_run word older
  obtain ⟨j, hj, hu⟩ := append_run word (frame word older)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs appendMachine appendMachine _ _ _ i j .accept ht hu
  exact ⟨k, by omega, hv⟩

def fourMachine : TM 114 := seq SavedWindow.copyClockMachine twoMachine

def fourFrame (input : BitString) (clock : Nat) (older : List Symbol) : List Symbol :=
  frame (List.replicate clock true)
    (frame (List.replicate clock true) (frame (List.replicate clock true) (SavedWindow.clockFrame input older)))

def fourTime (length clock : Nat) : Nat := 12 * clock * clock + 46 * clock + 2 * length + 36

theorem four_run (input : BitString) (clock : Nat) (older : List Symbol) :
    ∃ k, k ≤ fourTime input.length clock ∧
      steps fourMachine ⟨.running fourMachine.start, SavedInputReturn.outputTape input clock older⟩ k =
        ⟨.halted .accept, inputTape (List.replicate clock true) (fourFrame input clock older)⟩ := by
  obtain ⟨i, hi, ht⟩ := ReserveCopySpace.reserve_copy_run_explicit (List.replicate clock true) []
    (SavedWindow.clockFrame input older)
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs SavedWindow.enterMachine ReserveCopySpace.copyMachine _ _ _
    (2 * input.length + 2) i .accept (SavedWindow.enter_exact input clock older) ht
  simp only [List.map_nil, copied_eq] at hu
  obtain ⟨a, ha, hv⟩ := two_run (List.replicate clock true)
    (frame (List.replicate clock true) (SavedWindow.clockFrame input older))
  obtain ⟨k, hk, hw⟩ := seq_bounded_runs SavedWindow.copyClockMachine twoMachine _ _ _ j a .accept hu hv
  refine ⟨k, ?_, hw⟩
  simp only [ReserveCopySpace.reserveTime, List.length_replicate, List.length_nil, Nat.add_zero,
    Nat.mul_add, Nat.mul_zero, Nat.mul_left_comm clock 2] at hi
  simp only [appendTime, List.length_replicate] at ha
  unfold fourTime
  simp only [Nat.mul_assoc] at *
  omega

def growEntry : TM 1 where
  start := 0
  transition := fun _ s => ⟨.halted .accept, s, .left⟩

def growMachine : TM 7 := seq growEntry UnaryGrow.machine

theorem grow_run (clock : Nat) (older : List Symbol) :
    ∃ k, k ≤ 2 * clock + 5 ∧
      steps growMachine ⟨.running growMachine.start,
        inputTape (List.replicate clock true) (frame (List.replicate clock true) older)⟩ k =
        ⟨.halted .accept, UnaryGrow.cursorTape (clock + 1) (List.replicate clock true) (.mark :: older)⟩ := by
  have he : steps growEntry ⟨.running 0,
      inputTape (List.replicate clock true) (frame (List.replicate clock true) older)⟩ 1 =
      ⟨.halted .accept, UnaryGrow.cursorTape clock (List.replicate clock true) (.mark :: older)⟩ := by
    simp only [inputTape, frame, UnaryGrow.cursorTape, List.map_replicate, List.reverse_replicate, bitToSymbol]
    cases clock <;> rfl
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs growEntry UnaryGrow.machine _ _ _ 1
    (2 * (List.replicate clock true).length + 4) .accept he
    (UnaryGrow.grow_exact clock (List.replicate clock true) (.mark :: older))
  exact ⟨k, by simp only [List.length_replicate] at hk; omega, ht⟩

end PNP.TM.ClockCopies
