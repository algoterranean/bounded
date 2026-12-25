import PNP.TM.FramedMultiply

/-! Multiply outer and inner factors across a preserved unary middle field.
The extra field retains the tableau window width while row widths and total
variable counts are computed. Neither factor nor middle field enters control. -/

namespace PNP.TM.RemoteMultiply

open PNP.Strings PNP.Complexity Tape FramedOutput RemoteUnaryAppend

def inputTape (count middle factor index : Nat) (word : BitString) (capacity : Nat)
    (left right : List Symbol) : Tape :=
  FramedFor.inputTape count middle [] 0 left (RemoteAdd.suffix factor [] 0 (RemoteAdd.suffix index word capacity right))

def tail : TM 19 := seq FramedMultiply.body outward
def body : TM 21 := seq inward tail
def machine : TM 26 := FramedFor.controller body

theorem body_run (middle factor index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ FramedAdd.runtime factor index word.length + factor + 2 * middle + 6 ∧
      steps body ⟨.running body.start, RemoteAdd.inputTape middle factor index word (factor + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape middle factor (index + factor) word (spare + 1) left right⟩ := by
  obtain ⟨i, hi, ht⟩ := FramedMultiply.body_run factor index word spare (innerFrame middle left) right
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs FramedMultiply.body outward _ _ _ i (middle + 2) .accept ht
    (RemoteAdd.outward_run middle factor (index + factor) word (spare + 1) left right)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward tail _ _ _ (middle + 2) j .accept
    (RemoteAdd.inward_run middle factor index word (factor + spare + 1) left right) hu
  exact ⟨k, by omega, hr⟩

def bodyBudget (count middle factor index written : Nat) : Nat :=
  FramedMultiply.bodyBudget count factor index written + 2 * middle + 4
def runtime (count middle factor index written : Nat) : Nat :=
  count * (bodyBudget count middle factor index written + 2 * count + 4) + 2

theorem run (count middle factor index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count middle factor index word.length ∧
      steps machine ⟨.running machine.start, inputTape count middle factor index word (count * factor + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape middle factor (index + count * factor) word (spare + 1)
          (innerFrame count left) right⟩ := by
  let data := fun i => RemoteAdd.suffix middle [] 0 (RemoteAdd.suffix factor [] 0
    (RemoteAdd.suffix (index + i * factor) word ((count - i) * factor + spare + 1) right))
  obtain ⟨k, hk, hr⟩ := FramedSourceLoop.run body data count
    (bodyBudget count middle factor index word.length) left (by
      intro i hi frame
      obtain ⟨j, hj, ht⟩ := body_run middle factor (index + i * factor) word
        ((count - (i + 1)) * factor + spare) frame right
      have hm := Nat.mul_le_mul_right factor (show i ≤ count by omega)
      have hb := Nat.mul_le_mul_left factor
        (show 2 * (index + i * factor) + 4 * factor + 2 * word.length + 13 ≤
          2 * (index + count * factor) + 4 * factor + 2 * word.length + 13 by omega)
      refine ⟨j, ?_, ?_⟩
      · simp only [bodyBudget, FramedMultiply.bodyBudget, FramedAdd.runtime] at *
        omega
      · have hc : count - i = count - (i + 1) + 1 := by omega
        simpa only [data, FramedSourceLoop.marked, RemoteAdd.inputTape, RemoteAdd.suffix, FramedFor.inputTape,
          hc, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
          List.map_nil, List.replicate_zero, List.nil_append] using ht)
  refine ⟨k, hk, ?_⟩
  simpa only [machine, data, inputTape, FramedSourceLoop.inputTape, FramedSourceLoop.marked, RemoteAdd.inputTape,
    RemoteAdd.suffix, FramedFor.inputTape, Nat.zero_mul, Nat.add_zero, Nat.sub_zero, Nat.sub_self,
    Nat.zero_add, List.map_nil, List.replicate_zero, List.nil_append] using hr

def polynomial : Polynomial := Polynomial.add FramedMultiply.polynomial [0, 4, 2]

theorem runtime_eq (count middle factor index written : Nat) :
    runtime count middle factor index written = FramedMultiply.runtime count factor index written + count * (2 * middle + 4) := by
  simp only [runtime, bodyBudget, FramedMultiply.runtime, Nat.mul_add]
  omega

theorem runtime_le (count middle factor index written n : Nat) (h : count + middle + factor + index + written ≤ n) :
    runtime count middle factor index written ≤ polynomial.eval n := by
  have hf := FramedMultiply.runtime_le count factor index written n (by omega)
  have hm := Nat.mul_le_mul (show count ≤ n by omega) (show 2 * middle + 4 ≤ 2 * n + 4 by omega)
  have hp : Polynomial.eval [0, 4, 2] n = n * (2 * n + 4) := by simp [Polynomial.eval, Nat.add_comm, Nat.mul_comm]
  rw [runtime_eq, polynomial, Polynomial.eval_add, hp]
  omega

theorem input_blank_tail (count middle factor index : Nat) (word : BitString) (capacity : Nat) (left : List Symbol) :
    TapeEquiv (inputTape count middle factor index word capacity left []) (inputTape count middle factor index word 0 left []) := by
  refine ⟨rfl, ListEquiv.refl _, ?_⟩
  have ht := trailing_blanks_equiv (List.replicate count .one ++ .mark :: (List.replicate middle .one ++ .mark ::
    (List.replicate factor .one ++ .mark :: (List.replicate index .one ++ .mark :: word.map bitToSymbol)))) capacity
  simpa [inputTape, FramedFor.inputTape, RemoteAdd.suffix, SegmentScan.fromRight, List.append_assoc] using ht

theorem run_blank_tail (count middle factor index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime count middle factor index word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, inputTape count middle factor index word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape middle factor (index + count * factor) word 0 (innerFrame count left) []) := by
  obtain ⟨k, hk, ht⟩ := run count middle factor index word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (input_blank_tail _ _ _ _ _ (count * factor + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ 1 _)⟩

end PNP.TM.RemoteMultiply
