import PNP.TM.FramedOuterDecrement
import PNP.TM.FramedOutputEquiv

/-! Reset the outer of two unary registers while retaining the inner index,
output, frames and outer anchor. The loop count is read from the tape. -/

namespace PNP.TM.FramedOuterReset

open PNP.Strings FramedOutput Tape PNP.Complexity

def embed (q : Fin 31) : Fin 34 := ⟨q.val, by omega⟩
def resume : HaltState → MachineState 34
  | .accept => .running 31
  | .reject => .halted .reject

def machine : TM 34 where
  start := 31
  transition := fun q s =>
    if h : q.val < 31 then
      let tr := FramedOuterDecrement.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 31, .mark => ⟨.running 32, .mark, .right⟩
    | 32, .one => ⟨.running (embed FramedOuterDecrement.machine.start), .one, .left⟩
    | 32, .mark => ⟨.running 33, .mark, .left⟩
    | 33, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 31) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (FramedOuterDecrement.machine.transition q s).nextState,
        (FramedOuterDecrement.machine.transition q s).write, (FramedOuterDecrement.machine.transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

theorem step_succ (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2 * count + 4 * index + 4 * word.length + 19 ∧
      steps machine ⟨.running machine.start, FramedFor.inputTape (count + 1) index word (spare + 1) left right⟩ k =
        ⟨.running machine.start, FramedFor.inputTape count index word (spare + 2) left right⟩ := by
  let tail := List.replicate count Symbol.one ++ .mark :: (List.replicate index .one ++ .mark ::
    (word.map bitToSymbol ++ List.replicate (spare + 1) .blank ++ right))
  have h0 := SegmentScan.step_right machine 31 .mark .mark (.running 32) left (.one :: tail) rfl
  have h1 := SegmentScan.step_left machine 32 .one .one (.running (embed FramedOuterDecrement.machine.start))
    (.mark :: left) tail rfl
  have henter : steps machine
      ⟨.running machine.start, FramedFor.inputTape (count + 1) index word (spare + 1) left right⟩ 2 =
      ⟨.running (embed FramedOuterDecrement.machine.start), FramedFor.inputTape (count + 1) index word (spare + 1) left right⟩ := by
    simpa only [FramedFor.inputTape, List.replicate_succ, List.cons_append, tail] using
      chain (j := 1) h0 (k := 1) h1
  obtain ⟨a, ha, ht⟩ := FramedOuterDecrement.run_succ count index word spare left right
  obtain ⟨b, hb, hu⟩ := Subroutine.bounded_run FramedOuterDecrement.machine machine embed resume embedded_transition
    _ _ a .accept ht
  exact ⟨2 + b, by omega, chain henter hu⟩

def runtime (count index written : Nat) : Nat := count * (2 * count + 4 * index + 4 * written + 19) + 3

theorem run (count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count index word.length ∧
      steps machine ⟨.running machine.start, FramedFor.inputTape count index word (spare + 1) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape 0 index word (spare + count + 1) left right⟩ := by
  induction count generalizing spare with
  | zero => exact ⟨3, by simp [runtime], by simp only [Nat.add_zero]; rfl⟩
  | succ count ih =>
      obtain ⟨a, ha, ht⟩ := step_succ count index word spare left right
      obtain ⟨b, hb, hu⟩ := ih (spare + 1)
      refine ⟨a + b, ?_, ?_⟩
      · have hp := Nat.mul_le_mul_left count
          (show 2 * count + 4 * index + 4 * word.length + 19 ≤ 2 * (count + 1) + 4 * index + 4 * word.length + 19 by omega)
        simp only [runtime] at hb ⊢
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using chain ht hu

def polynomial : Polynomial := [3, 19, 4]

theorem runtime_le (count index written n : Nat) (h : count + index + written ≤ n) :
    runtime count index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2 * count + 4 * index + 4 * written + 19 ≤ 4 * n + 19 by omega)
  have he : n * (4 * n + 19) = 4 * n * n + 19 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  have hb : polynomial.eval n = 4 * n * n + 19 * n + 3 := by
    simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  rw [runtime, hb]
  omega

theorem run_blank_tail (count index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime count index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, FramedFor.inputTape count index word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual (FramedFor.inputTape 0 index word 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run count index word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine (FramedFor.input_blank_tail _ _ _ 1 left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (FramedFor.input_blank_tail _ _ _ _ _)⟩

end PNP.TM.FramedOuterReset
