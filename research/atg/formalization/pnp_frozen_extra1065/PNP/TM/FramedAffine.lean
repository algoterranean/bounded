import PNP.TM.FramedAdd
import PNP.TM.Repeat
import PNP.TM.RemoteUnaryAppend

/-! Fixed-coefficient arithmetic on two unary fields: index += factor*count
+ offset. Only factor and offset are compiled constants. The source count and
initial index remain tape data, and the binary output and both frames survive. -/

namespace PNP.TM.FramedAffine

open PNP.Strings PNP.Complexity Tape FramedOutput RemoteUnaryAppend

def offsetMachine (offset : Nat) := Repeat.machine FramedIncrement.machine offset
def offsetRuntime (offset index written : Nat) : Nat := offset * (2 * index + 2 * offset + 2 * written + 9) + 1

theorem offset_run (offset index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ offsetRuntime offset index word.length ∧
      steps (offsetMachine offset) ⟨.running (offsetMachine offset).start,
        layout index word (offset + spare + 1) left right⟩ k =
        ⟨.halted .accept, layout (index + offset) word (spare + 1) left right⟩ := by
  induction offset generalizing index with
  | zero => exact ⟨1, by simp [offsetRuntime], by simp only [Nat.zero_add, Nat.add_zero]; rfl⟩
  | succ offset ih =>
      obtain ⟨i, hi, ht⟩ := FramedIncrement.run index word (offset + spare) left right
      obtain ⟨j, hj, hu⟩ := ih (index + 1)
      obtain ⟨k, hk, hr⟩ := seq_bounded_runs FramedIncrement.machine (offsetMachine offset) _ _ _ i j .accept ht hu
      refine ⟨k, ?_, ?_⟩
      · simp only [offsetRuntime, Nat.mul_add, Nat.add_mul, Nat.one_mul] at *
        omega
      · simpa only [offsetMachine, Repeat.machine, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

def body (factor : Nat) : FramedFor.Body (Repeat.size 10 factor) where
  machine := offsetMachine factor
  emit := fun _ => []
  stride := factor
  runtime := offsetRuntime factor
  runtime_mono := by
    intro i j a b hi ha
    exact Nat.add_le_add_right (Nat.mul_le_mul_left factor (by omega)) 1
  run := by
    intro index word spare left right
    simpa using offset_run factor index word spare left right

def machine (factor offset : Nat) : TM (Repeat.size 10 factor + 5 + Repeat.size 10 offset) :=
  seq (FramedFor.machine (body factor)) (offsetMachine offset)

theorem output_eq (factor index count : Nat) : FramedFor.output (body factor) index count = [] := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih => exact ih (index + factor)

def runtime (factor offset count index written : Nat) : Nat :=
  count * (offsetRuntime factor (index + count * factor) written + 2 * count + 4) + 2 +
    offsetRuntime offset (index + count * factor) written

theorem run (factor offset count index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime factor offset count index word.length ∧
      steps (machine factor offset) ⟨.running (machine factor offset).start,
        FramedFor.inputTape count index word (count * factor + offset + spare + 1) left right⟩ k =
        ⟨.halted .accept, layout (index + count * factor + offset) word (spare + 1)
          (innerFrame count left) right⟩ := by
  obtain ⟨i, hi, ht⟩ := FramedFor.run (body factor) count index word (offset + spare) left right
  simp only [FramedFor.space, FramedFor.iterationBound, output_eq] at hi ht
  simp only [body, List.length_nil, List.append_nil, Nat.add_zero] at hi ht
  obtain ⟨j, hj, hu⟩ := offset_run offset (index + count * factor) word spare (innerFrame count left) right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (FramedFor.machine (body factor)) (offsetMachine offset)
    _ _ _ i j .accept ht hu
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa only [Nat.add_assoc] using hr

def offsetPolynomial (offset : Nat) : Polynomial := [offset * (2 * offset + 9) + 1, 2 * offset]
def growthPolynomial (factor : Nat) : Polynomial := [0, factor + 1]
def polynomial (factor offset : Nat) : Polynomial := Polynomial.add
  (2 :: Polynomial.add (Polynomial.compose (offsetPolynomial factor) (growthPolynomial factor)) [4, 2])
  (Polynomial.compose (offsetPolynomial offset) (growthPolynomial factor))

theorem offsetRuntime_le (offset index written n : Nat) (h : index + written ≤ n) :
    offsetRuntime offset index written ≤ (offsetPolynomial offset).eval n := by
  have hm := Nat.mul_le_mul_left offset (show 2 * index + 2 * offset + 2 * written + 9 ≤ 2 * n + 2 * offset + 9 by omega)
  have he : (offsetPolynomial offset).eval n = offset * (2 * n + 2 * offset + 9) + 1 := by
    simp [offsetPolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rw [offsetRuntime, he]
  omega

theorem growth_le (factor count index written n : Nat) (h : count + index + written ≤ n) :
    index + count * factor + written ≤ (growthPolynomial factor).eval n := by
  have hm := Nat.mul_le_mul_right factor (show count ≤ n by omega)
  have he : (growthPolynomial factor).eval n = n * factor + n := by
    simp [growthPolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm]
  rw [he]
  omega

theorem runtime_le (factor offset count index written n : Nat) (h : count + index + written ≤ n) :
    runtime factor offset count index written ≤ (polynomial factor offset).eval n := by
  have hg := growth_le factor count index written n h
  have hb := offsetRuntime_le factor (index + count * factor) written _ hg
  have ho := offsetRuntime_le offset (index + count * factor) written _ hg
  have hm := Nat.mul_le_mul (show count ≤ n by omega)
    (show offsetRuntime factor (index + count * factor) written + 2 * count + 4 ≤
      (offsetPolynomial factor).eval ((growthPolynomial factor).eval n) + (4 + n * 2) by omega)
  simp only [polynomial, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval, Nat.mul_zero, Nat.add_zero]
  simp only [runtime]
  omega

theorem run_blank_tail (factor offset count index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime factor offset count index word.length ∧ ∃ actual,
      steps (machine factor offset) ⟨.running (machine factor offset).start,
        FramedFor.inputTape count index word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (index + count * factor + offset) word 0 (innerFrame count left) []) := by
  obtain ⟨k, hk, ht⟩ := run factor offset count index word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine factor offset)
    (FramedFor.input_blank_tail _ _ _ (count * factor + offset + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

end PNP.TM.FramedAffine
