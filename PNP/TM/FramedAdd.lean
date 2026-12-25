import PNP.TM.FramedIncrement
import PNP.TM.FramedFor
import PNP.TM.FramedOutputEquiv

/-! Add the outer unary source to the inner index while preserving source,
output and frames. A concrete ten-state increment body in the physical counted
loop yields this fifteen-state machine; no arithmetic oracle is used. -/

namespace PNP.TM.FramedAdd

open PNP.Strings FramedOutput Tape PNP.Complexity

def body : FramedFor.Body 10 where
  machine := FramedIncrement.machine
  emit := fun _ => []
  stride := 1
  runtime := fun index written => 2 * index + 2 * written + 9
  runtime_mono := by intro i j a b hi ha; omega
  run := by
    intro index word spare leftFrame rightFrame
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      FramedIncrement.run index word spare leftFrame rightFrame

def machine : TM 15 := FramedFor.machine body

theorem output_eq (index count : Nat) : FramedFor.output body index count = [] := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih => exact ih (index + 1)

theorem space_eq (index count : Nat) : FramedFor.space body index count = count := by
  rw [FramedFor.space, output_eq]
  simp [body]

theorem iterationBound_eq (index count written : Nat) :
    FramedFor.iterationBound body index count written = 2 * index + 4 * count + 2 * written + 13 := by
  rw [FramedFor.iterationBound, output_eq]
  simp only [body, Nat.mul_one, List.length_nil, Nat.add_zero, Nat.mul_add]
  omega

def runtime (count index written : Nat) : Nat := count * (2 * index + 4 * count + 2 * written + 13) + 2

theorem run (count index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime count index word.length ∧
      steps machine
        ⟨.running machine.start, FramedFor.inputTape count index word (count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (index + count) word (spare + 1)
          (List.replicate count .one ++ .mark :: leftFrame) rightFrame⟩ := by
  have hr := FramedFor.run body count index word spare leftFrame rightFrame
  simpa only [space_eq, output_eq, iterationBound_eq, show body.stride = 1 from rfl,
    Nat.mul_one, List.append_nil] using hr

def polynomial : Polynomial := [2, 13, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 13 * n + 2 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (count index written n : Nat) (h : count + index + written ≤ n) :
    runtime count index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega) (show 2 * index + 4 * count + 2 * written + 13 ≤ 4 * n + 13 by omega)
  have he : n * (4 * n + 13) = 4 * n * n + 13 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hp
  rw [runtime, polynomial_eval]
  omega

theorem run_blank_tail (count index : Nat) (word : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ runtime count index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, FramedFor.inputTape count index word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (index + count) word 0 (List.replicate count .one ++ .mark :: leftFrame) []) := by
  obtain ⟨k, hk, ht⟩ := run count index word 0 leftFrame []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (FramedFor.input_blank_tail count index word (count + 0 + 1) leftFrame).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

end PNP.TM.FramedAdd
