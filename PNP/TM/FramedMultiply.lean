import PNP.TM.FramedAdd
import PNP.TM.FramedSourceLoop
import PNP.TM.RemoteAdd

/-! Multiply two unary fields into a third, preserving both factors and the
binary output. The fixed outer controller invokes the actual addition machine
once per outer source cell. All loop counts are tape data. -/

namespace PNP.TM.FramedMultiply

open PNP.Strings PNP.Complexity Tape FramedOutput RemoteUnaryAppend

def body : TM 17 := seq FramedAdd.machine outward
def machine : TM 22 := FramedFor.controller body

theorem body_run (factor index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ FramedAdd.runtime factor index word.length + factor + 2 ∧
      steps body ⟨.running body.start, FramedFor.inputTape factor index word (factor + spare + 1) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape factor (index + factor) word (spare + 1) left right⟩ := by
  obtain ⟨i, hi, ht⟩ := FramedAdd.run factor index word spare left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs FramedAdd.machine outward _ _ _ i (factor + 2) .accept ht
    (outward_run factor (index + factor) word (spare + 1) left right)
  exact ⟨k, by omega, hr⟩

def bodyBudget (count factor index written : Nat) : Nat :=
  FramedAdd.runtime factor (index + count * factor) written + factor + 2

def runtime (count factor index written : Nat) : Nat :=
  count * (bodyBudget count factor index written + 2 * count + 4) + 2

theorem run (count factor index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count factor index word.length ∧
      steps machine ⟨.running machine.start,
        RemoteAdd.inputTape count factor index word (count * factor + spare + 1) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape factor (index + count * factor) word (spare + 1)
          (innerFrame count left) right⟩ := by
  let data := fun i => RemoteAdd.suffix factor [] 0
    (RemoteAdd.suffix (index + i * factor) word ((count - i) * factor + spare + 1) right)
  obtain ⟨k, hk, hr⟩ := FramedSourceLoop.run body data count
    (bodyBudget count factor index word.length) left (by
      intro i hi frame
      obtain ⟨j, hj, ht⟩ := body_run factor (index + i * factor) word
        ((count - (i + 1)) * factor + spare) frame right
      have hm := Nat.mul_le_mul_right factor (show i ≤ count by omega)
      have hb := Nat.mul_le_mul_left factor
        (show 2 * (index + i * factor) + 4 * factor + 2 * word.length + 13 ≤
          2 * (index + count * factor) + 4 * factor + 2 * word.length + 13 by omega)
      refine ⟨j, ?_, ?_⟩
      · simp only [bodyBudget, FramedAdd.runtime] at *
        omega
      · have hc : count - i = count - (i + 1) + 1 := by omega
        simpa only [data, FramedSourceLoop.marked, RemoteAdd.suffix, FramedFor.inputTape,
          hc, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
          List.map_nil, List.replicate_zero, List.nil_append] using ht)
  refine ⟨k, hk, ?_⟩
  simpa only [machine, data, FramedSourceLoop.inputTape, FramedSourceLoop.marked, RemoteAdd.inputTape,
    RemoteAdd.suffix, FramedFor.inputTape, Nat.zero_mul, Nat.add_zero, Nat.sub_zero, Nat.sub_self,
    Nat.zero_add, List.map_nil, List.replicate_zero, List.nil_append] using hr

def polynomial : Polynomial := [2, 8, 16, 4, 2]

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = 2 * n * n * n * n + 4 * n * n * n + 16 * n * n + 8 * n + 2 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem runtime_le (count factor index written n : Nat) (h : count + factor + index + written ≤ n) :
    runtime count factor index written ≤ polynomial.eval n := by
  have hp := Nat.mul_le_mul (show count ≤ n by omega) (show factor ≤ n by omega)
  have hb : 2 * (index + count * factor) + 4 * factor + 2 * written + 13 ≤ 2 * n * n + 4 * n + 13 := by
    simp only [Nat.mul_assoc]
    omega
  have ha := Nat.mul_le_mul (show factor ≤ n by omega) hb
  have he : n * (2 * n * n + 4 * n + 13) = 2 * n * n * n + 4 * n * n + 13 * n := by
    simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at ha
  have hc : bodyBudget count factor index written + 2 * count + 4 ≤
      2 * n * n * n + 4 * n * n + 16 * n + 8 := by
    simp only [bodyBudget, FramedAdd.runtime]
    simp only [Nat.mul_assoc] at ha ⊢
    omega
  have ht := Nat.mul_le_mul (show count ≤ n by omega) hc
  have he' : n * (2 * n * n * n + 4 * n * n + 16 * n + 8) =
      2 * n * n * n * n + 4 * n * n * n + 16 * n * n + 8 * n := by
    simp [Nat.mul_add, Nat.mul_comm]
  rw [he'] at ht
  rw [runtime, polynomial_eval]
  omega

theorem run_blank_tail (count factor index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime count factor index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape count factor index word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (FramedFor.inputTape factor (index + count * factor) word 0 (innerFrame count left) []) := by
  obtain ⟨k, hk, ht⟩ := run count factor index word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ (count * factor + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (FramedFor.input_blank_tail _ _ _ 1 _)⟩

end PNP.TM.FramedMultiply
