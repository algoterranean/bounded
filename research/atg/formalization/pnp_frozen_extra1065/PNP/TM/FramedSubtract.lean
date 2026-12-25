import PNP.TM.FramedDecrement
import PNP.TM.FramedFor
import PNP.TM.FramedOutputEquiv

/-!
# Subtract a preserved outer source from the inner unary index

The same five-state physical source controller invokes the eleven-state
decrement machine. Each decrement compacts the output and recovers one blank.
The non-underflow contract supplies an inner index `base + count`; the finite
control receives neither number. Source, output, and exterior frames survive.
-/

namespace PNP.TM.FramedSubtract

open PNP.Strings SegmentScan FramedOutput FramedFor Tape PNP.Complexity

def machine : TM 16 := controller FramedDecrement.machine

theorem subtract_one (used remaining index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * index + 4 * word.length + 2 * remaining + 13 ∧
      steps machine
        ⟨.running (control 0), cursorTape used (remaining + 1) (index + 1) word
          (spare + 1) leftFrame rightFrame⟩ k =
        ⟨.running (control 0), cursorTape (used + 1) remaining index word
          (spare + 2) leftFrame rightFrame⟩ := by
  obtain ⟨j, hj, hu⟩ := Subroutine.bounded_run FramedDecrement.machine machine embed resume
    (controller_embedded_transition FramedDecrement.machine) _ _ _ .accept
    (FramedDecrement.run_succ index word spare (holeFrame used remaining leftFrame) rightFrame)
  refine ⟨remaining + 2 + j + (remaining + 2), by omega, ?_⟩
  exact chain (chain
    (controller_enter FramedDecrement.machine used remaining (index + 1) word (spare + 1) leftFrame rightFrame) hu)
    (controller_restore FramedDecrement.machine used remaining index word (spare + 2) leftFrame rightFrame)

theorem loop_run (used count base : Nat) (word : BitString) (spare budget : Nat)
    (leftFrame rightFrame : List Symbol)
    (hb : 2 * base + 4 * count + 4 * word.length + 13 ≤ budget) :
    ∃ k, k ≤ count * budget + 1 ∧
      steps machine
        ⟨.running (control 0), cursorTape used count (base + count) word (spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout base word (spare + count + 1)
          (List.replicate (used + count) .one ++ .mark :: leftFrame) rightFrame⟩ := by
  induction count generalizing used spare with
  | zero =>
      refine ⟨1, by simp, ?_⟩
      simp [machine, cursorTape, layout, steps, step, fromRight,
        Tape.read, controller_control_transition, Tape.write, applyMove]
  | succ count ih =>
      obtain ⟨i, hi, ht⟩ := subtract_one used count (base + count) word spare leftFrame rightFrame
      obtain ⟨j, hj, hu⟩ := ih (used + 1) (spare + 1) (by omega)
      refine ⟨i + j, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hr := chain ht hu
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def runtime (count base written : Nat) : Nat := count * (2 * base + 4 * count + 4 * written + 13) + 2

theorem run (count base : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime count base word.length ∧
      steps machine
        ⟨.running machine.start, inputTape count (base + count) word (spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout base word (spare + count + 1)
          (List.replicate count .one ++ .mark :: leftFrame) rightFrame⟩ := by
  have hstart : steps machine
      ⟨.running machine.start, inputTape count (base + count) word (spare + 1) leftFrame rightFrame⟩ 1 =
      ⟨.running (control 0), cursorTape 0 count (base + count) word (spare + 1) leftFrame rightFrame⟩ := by
    have hs := step_right machine (control 4) .mark .mark (.running (control 0)) leftFrame
      (List.replicate count .one ++ .mark :: (List.replicate (base + count) .one ++ .mark ::
        (word.map bitToSymbol ++ List.replicate (spare + 1) .blank ++ rightFrame)))
      (by exact controller_control_transition FramedDecrement.machine 4 .mark)
    simpa [inputTape, cursorTape] using hs
  obtain ⟨k, hk, ht⟩ := loop_run 0 count base word spare
    (2 * base + 4 * count + 4 * word.length + 13) leftFrame rightFrame (Nat.le_refl _)
  refine ⟨1 + k, by simp only [runtime]; omega, ?_⟩
  simpa only [Nat.zero_add] using chain hstart ht

def polynomial : Polynomial := [2, 13, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 13 * n + 2 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (count base written n : Nat) (h : count + base + written ≤ n) :
    runtime count base written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2 * base + 4 * count + 4 * written + 13 ≤ 4 * n + 13 by omega)
  have he : n * (4 * n + 13) = 4 * n * n + 13 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [runtime, polynomial_eval]
  omega

theorem run_blank_tail (count base : Nat) (word : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ runtime count base word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape count (base + count) word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
          (layout base word 0 (List.replicate count .one ++ .mark :: leftFrame) []) := by
  obtain ⟨k, hk, ht⟩ := run count base word 0 leftFrame []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (input_blank_tail count (base + count) word 1 leftFrame).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ _ _)⟩

end PNP.TM.FramedSubtract
