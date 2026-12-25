import PNP.TM.FramedDecrement
import PNP.TM.Subroutine
import PNP.TM.FramedOutputEquiv

/-! Reset the framed index to zero by a tape-controlled decrement loop.
The fourteen-state machine preserves output and both frames, restores its
left anchor, and recovers the erased index cells as trailing blank capacity. -/

namespace PNP.TM.FramedReset

open PNP.Strings FramedOutput Tape PNP.Complexity

def embed (q : Fin 11) : Fin 14 := ⟨q.val, by omega⟩
def resume : HaltState → MachineState 14
  | .accept => .running 11
  | .reject => .halted .reject

def machine : TM 14 where
  start := 11
  transition := fun q s =>
    if h : q.val < 11 then
      let tr := FramedDecrement.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 11, .mark => ⟨.running 12, .mark, .right⟩
    | 12, .one => ⟨.running (embed FramedDecrement.machine.start), .one, .left⟩
    | 12, .mark => ⟨.running 13, .mark, .left⟩
    | 13, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 11) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (FramedDecrement.machine.transition q s).nextState,
        (FramedDecrement.machine.transition q s).write, (FramedDecrement.machine.transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

theorem step_succ (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * index + 4 * word.length + 11 ∧
      steps machine ⟨.running machine.start, layout (index + 1) word (spare + 1) leftFrame rightFrame⟩ k =
        ⟨.running machine.start, layout index word (spare + 2) leftFrame rightFrame⟩ := by
  have henter : steps machine
      ⟨.running machine.start, layout (index + 1) word (spare + 1) leftFrame rightFrame⟩ 2 =
      ⟨.running (embed FramedDecrement.machine.start), layout (index + 1) word (spare + 1) leftFrame rightFrame⟩ := by
    let tail := List.replicate index Symbol.one ++ .mark ::
      (word.map bitToSymbol ++ List.replicate (spare + 1) Symbol.blank ++ rightFrame)
    have hright := SegmentScan.step_right machine 11 .mark .mark (.running 12)
      leftFrame (.one :: tail) rfl
    have hleft := SegmentScan.step_left machine 12 .one .one
      (.running (embed FramedDecrement.machine.start)) (.mark :: leftFrame) tail rfl
    have ht := chain (j := 1) hright (k := 1) hleft
    simpa only [layout, List.replicate_succ, List.cons_append, tail] using ht
  obtain ⟨k, hk, ht⟩ := Subroutine.bounded_run FramedDecrement.machine machine embed resume
    embedded_transition _ _ _ .accept (FramedDecrement.run_succ index word spare leftFrame rightFrame)
  exact ⟨2 + k, by omega, chain henter ht⟩

theorem run_zero (word : BitString) (spare : Nat) (leftFrame rightFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout 0 word spare leftFrame rightFrame⟩ 3 =
      ⟨.halted .accept, layout 0 word spare leftFrame rightFrame⟩ := rfl

def runtime (index written : Nat) : Nat := index * (2 * index + 4 * written + 11) + 3

theorem run (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧
      steps machine ⟨.running machine.start, layout index word (spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout 0 word (spare + index + 1) leftFrame rightFrame⟩ := by
  induction index generalizing spare with
  | zero =>
      refine ⟨3, by simp [runtime], ?_⟩
      simpa using run_zero word (spare + 1) leftFrame rightFrame
  | succ index ih =>
      obtain ⟨i, hi, ht⟩ := step_succ index word spare leftFrame rightFrame
      obtain ⟨j, hj, hu⟩ := ih (spare + 1)
      refine ⟨i + j, ?_, ?_⟩
      · have hp := Nat.mul_le_mul_left index
          (show 2 * index + 4 * word.length + 11 ≤ 2 * (index + 1) + 4 * word.length + 11 by omega)
        simp only [runtime] at hj ⊢
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hr := chain ht hu
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

def polynomial : Polynomial := [3, 11, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 11 * n + 3 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (index written n : Nat) (h : index + written ≤ n) : runtime index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show index ≤ n by omega) (show 2 * index + 4 * written + 11 ≤ 4 * n + 11 by omega)
  have he : n * (4 * n + 11) = 4 * n * n + 11 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [runtime, polynomial_eval]
  omega

theorem run_blank_tail (index : Nat) (word : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, layout index word 0 leftFrame []⟩ k = ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (layout 0 word 0 leftFrame []) := by
  obtain ⟨k, hk, ht⟩ := run index word 0 leftFrame []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine (layout_blank_tail index word 1 leftFrame).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail 0 word (0 + index + 1) leftFrame)⟩

end PNP.TM.FramedReset
