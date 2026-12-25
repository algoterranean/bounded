import PNP.TM.FramedIncrement
import PNP.TM.RemoteUnaryAppend
import PNP.TM.FramedOutputEquiv

/-!
# Add an outer source through a preserved middle register

Three unary fields precede the binary output: source, middle, destination.
The nineteen-state machine uses the physical source loop around a fourteen-
state body that navigates through the middle field, increments the destination,
and returns. The source and middle values survive, as do both exterior frames.
The final cursor is the middle anchor, the guard writer's entry position.
-/

namespace PNP.TM.RemoteAdd

open PNP.Strings SegmentScan FramedOutput RemoteUnaryAppend Tape PNP.Complexity

def suffix (index : Nat) (word : BitString) (capacity : Nat) (rightFrame : List Symbol) : List Symbol :=
  List.replicate index .one ++ .mark :: (word.map bitToSymbol ++ List.replicate capacity .blank ++ rightFrame)

def inputTape (count middle index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) : Tape :=
  FramedFor.inputTape count middle [] 0 leftFrame (suffix index word capacity rightFrame)

def cursorTape (used count middle index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) : Tape :=
  FramedFor.cursorTape used count middle [] 0 leftFrame (suffix index word capacity rightFrame)

theorem inward_run (count middle index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps inward ⟨.running inward.start, inputTape count middle index word capacity leftFrame rightFrame⟩
      (count + 2) = ⟨.halted .accept,
        FramedFor.inputTape middle index word capacity (innerFrame count leftFrame) rightFrame⟩ :=
  RemoteUnaryAppend.inward_run count middle [] 0 leftFrame (suffix index word capacity rightFrame)

theorem outward_run (count middle index : Nat) (word : BitString) (capacity : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps outward ⟨.running outward.start,
      FramedFor.inputTape middle index word capacity (innerFrame count leftFrame) rightFrame⟩
      (count + 2) = ⟨.halted .accept, inputTape count middle index word capacity leftFrame rightFrame⟩ :=
  RemoteUnaryAppend.outward_run count middle [] 0 leftFrame (suffix index word capacity rightFrame)

def body : TM 14 := seq inward (seq FramedIncrement.machine outward)
def machine : TM 19 := FramedFor.controller body

theorem body_run (middle index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * middle + 2 * index + 2 * word.length + 13 ∧
      steps body ⟨.running body.start, FramedFor.inputTape middle index word (spare + 2) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle (index + 1) word (spare + 1) leftFrame rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedIncrement.run index word spare (innerFrame middle leftFrame) rightFrame
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs FramedIncrement.machine outward _ _ _ a (middle + 2) .accept ht
    (RemoteUnaryAppend.outward_run middle (index + 1) word (spare + 1) leftFrame rightFrame)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward (seq FramedIncrement.machine outward) _ _ _ (middle + 2) b .accept
    (RemoteUnaryAppend.inward_run middle index word (spare + 2) leftFrame rightFrame) hu
  exact ⟨k, by omega, hr⟩

theorem add_one (used remaining middle index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * middle + 2 * index + 2 * word.length + 2 * remaining + 17 ∧
      steps machine
        ⟨.running (FramedFor.control 0), cursorTape used (remaining + 1) middle index word (spare + 2) leftFrame rightFrame⟩ k =
        ⟨.running (FramedFor.control 0), cursorTape (used + 1) remaining middle (index + 1) word (spare + 1) leftFrame rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := body_run middle index word spare (FramedFor.holeFrame used remaining leftFrame) rightFrame
  obtain ⟨b, hb, hu⟩ := Subroutine.bounded_run body machine FramedFor.embed FramedFor.resume
    (FramedFor.controller_embedded_transition body) _ _ _ .accept ht
  refine ⟨remaining + 2 + b + (remaining + 2), by omega, ?_⟩
  exact chain (chain
    (FramedFor.controller_enter body used remaining middle [] 0 leftFrame (suffix index word (spare + 2) rightFrame)) hu)
    (FramedFor.controller_restore body used remaining middle [] 0 leftFrame (suffix (index + 1) word (spare + 1) rightFrame))

theorem loop_run (used count middle index : Nat) (word : BitString) (spare budget : Nat)
    (leftFrame rightFrame : List Symbol)
    (hb : 2 * middle + 2 * index + 4 * count + 2 * word.length + 17 ≤ budget) :
    ∃ k, k ≤ count * budget + 1 ∧
      steps machine
        ⟨.running (FramedFor.control 0), cursorTape used count middle index word (count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle (index + count) word (spare + 1)
          (innerFrame (used + count) leftFrame) rightFrame⟩ := by
  induction count generalizing used index with
  | zero =>
      refine ⟨1, by simp, ?_⟩
      simp [machine, cursorTape, suffix, FramedFor.cursorTape, FramedFor.inputTape, innerFrame,
        steps, step, fromRight, Tape.read, FramedFor.controller_control_transition, Tape.write, applyMove]
  | succ count ih =>
      obtain ⟨a, ha, ht⟩ := add_one used count middle index word (count + spare) leftFrame rightFrame
      obtain ⟨b, hb', hu⟩ := ih (used + 1) (index + 1) (by omega)
      refine ⟨a + b, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hr := chain ht hu
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def runtime (count middle index written : Nat) : Nat :=
  count * (2 * middle + 2 * index + 4 * count + 2 * written + 17) + 2

theorem run (count middle index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime count middle index word.length ∧
      steps machine ⟨.running machine.start,
        inputTape count middle index word (count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle (index + count) word (spare + 1)
          (innerFrame count leftFrame) rightFrame⟩ := by
  have hstart : steps machine ⟨.running machine.start,
      inputTape count middle index word (count + spare + 1) leftFrame rightFrame⟩ 1 =
      ⟨.running (FramedFor.control 0), cursorTape 0 count middle index word (count + spare + 1) leftFrame rightFrame⟩ := by
    have hs := step_right machine (FramedFor.control 4) .mark .mark (.running (FramedFor.control 0)) leftFrame
      (List.replicate count .one ++ .mark ::
        (List.replicate middle .one ++ .mark :: suffix index word (count + spare + 1) rightFrame))
      (by exact FramedFor.controller_control_transition body 4 .mark)
    simpa [inputTape, cursorTape, FramedFor.inputTape, FramedFor.cursorTape] using hs
  obtain ⟨k, hk, ht⟩ := loop_run 0 count middle index word spare
    (2 * middle + 2 * index + 4 * count + 2 * word.length + 17) leftFrame rightFrame (Nat.le_refl _)
  refine ⟨1 + k, by simp only [runtime]; omega, ?_⟩
  simpa only [Nat.zero_add] using chain hstart ht

def polynomial : Polynomial := [2, 17, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 17 * n + 2 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (count middle index written n : Nat) (h : count + middle + index + written ≤ n) :
    runtime count middle index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2 * middle + 2 * index + 4 * count + 2 * written + 17 ≤ 4 * n + 17 by omega)
  have he : n * (4 * n + 17) = 4 * n * n + 17 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [runtime, polynomial_eval]
  omega

theorem input_blank_tail (count middle index : Nat) (word : BitString) (capacity : Nat) (leftFrame : List Symbol) :
    TapeEquiv (inputTape count middle index word capacity leftFrame []) (inputTape count middle index word 0 leftFrame []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have ht := trailing_blanks_equiv (List.replicate count .one ++ .mark ::
    (List.replicate middle .one ++ .mark :: (List.replicate index .one ++ .mark :: word.map bitToSymbol))) capacity
  simpa [inputTape, FramedFor.inputTape, suffix, fromRight, List.append_assoc] using ht

theorem run_blank_tail (count middle index : Nat) (word : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ runtime count middle index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape count middle index word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (FramedFor.inputTape middle (index + count) word 0 (innerFrame count leftFrame) []) := by
  obtain ⟨k, hk, ht⟩ := run count middle index word 0 leftFrame []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (input_blank_tail count middle index word (count + 0 + 1) leftFrame).symm ht
  exact ⟨k, hk, actual, ha, he.trans (FramedFor.input_blank_tail _ _ _ 1 _)⟩

end PNP.TM.RemoteAdd
