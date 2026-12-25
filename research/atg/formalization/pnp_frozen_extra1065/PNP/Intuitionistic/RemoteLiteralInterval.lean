import PNP.Intuitionistic.LiteralInterval
import PNP.TM.FramedSourceLoop
import PNP.TM.RemoteAdd

/-! Emit a signed consecutive interval through a preserved middle register.
The outer count controls a fixed 41-state machine; indices, lengths and output
growth remain tape data. This retains the suffix length of a one-hot pattern
while its negative prefix is written. -/

namespace PNP.Intuitionistic.SATArithmetic.RemoteLiteralInterval

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def tail (positive : Bool) : TM 34 := seq (LiteralStep.machine positive) outward
def body (positive : Bool) : TM 36 := seq inward (tail positive)
def machine (positive : Bool) : TM 41 := FramedFor.controller (body positive)

theorem body_run (positive : Bool) (middle index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ LiteralStep.runtime index word.length + 2 * middle + 4 ∧
      steps (body positive) ⟨.running (body positive).start,
        FramedFor.inputTape middle index word (index + 4 + spare + 1) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle (index + 1) (word ++ CNFEncoding.literal ⟨index, positive⟩)
          (spare + 1) left right⟩ := by
  obtain ⟨i, hi, ht⟩ := LiteralStep.run positive index word spare (innerFrame middle left) right
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs (LiteralStep.machine positive) outward _ _ _ i (middle + 2) .accept ht
    (outward_run middle (index + 1) (word ++ CNFEncoding.literal ⟨index, positive⟩) (spare + 1) left right)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward (tail positive) _ _ _ (middle + 2) j .accept
    (inward_run middle index word (index + 4 + spare + 1) left right) hu
  exact ⟨k, by omega, hr⟩

def runtime (positive : Bool) (start count middle written : Nat) : Nat :=
  LiteralInterval.runtime positive start count written + count * (2 * middle + 4)

theorem run (positive : Bool) (count middle start : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime positive start count middle word.length ∧
      steps (machine positive) ⟨.running (machine positive).start,
        RemoteAdd.inputTape count middle start word (LiteralInterval.space positive start count + spare + 1) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle (start + count) (word ++ LiteralInterval.bits positive start count)
          (spare + 1) (innerFrame count left) right⟩ := by
  let cap := LiteralInterval.space positive start count
  let data := fun i => RemoteAdd.suffix middle [] 0
    (RemoteAdd.suffix (start + i) (word ++ LiteralInterval.bits positive start i)
      (cap - LiteralInterval.space positive start i + spare + 1) right)
  obtain ⟨k, hk, hr⟩ := FramedSourceLoop.run (body positive) data count
    (LiteralStep.runtime (start + count) (word.length + (LiteralInterval.bits positive start count).length) + 2 * middle + 4)
    left (by
      intro i hi frame
      obtain ⟨j, hj, ht⟩ := body_run positive middle (start + i) (word ++ LiteralInterval.bits positive start i)
        (cap - LiteralInterval.space positive start (i + 1) + spare) frame right
      have hl := LiteralInterval.bits_length_mono positive start i count (by omega)
      have hm := LiteralStep.runtime_mono (show start + i ≤ start + count by omega)
        (show (word ++ LiteralInterval.bits positive start i).length ≤
          word.length + (LiteralInterval.bits positive start count).length by simp only [List.length_append]; omega)
      have hs := LiteralInterval.space_succ positive start i
      have hc := LiteralInterval.space_mono positive start (i + 1) count (by omega)
      have hcap : start + i + 4 + (cap - LiteralInterval.space positive start (i + 1) + spare) + 1 =
          cap - LiteralInterval.space positive start i + spare + 1 := by simp only [cap] at *; omega
      rw [hcap] at ht
      refine ⟨j, by omega, ?_⟩
      simpa only [data, FramedSourceLoop.marked, RemoteAdd.suffix, FramedFor.inputTape,
        LiteralInterval.bits_succ_last, List.map_nil, List.replicate_zero, List.nil_append,
        List.append_assoc, Nat.add_assoc] using ht)
  refine ⟨k, ?_, ?_⟩
  · simp only [runtime, LiteralInterval.runtime, Nat.mul_add] at hk ⊢
    omega
  · simpa only [machine, data, cap, FramedSourceLoop.inputTape, FramedSourceLoop.marked, RemoteAdd.inputTape,
      RemoteAdd.suffix, FramedFor.inputTape, LiteralInterval.bits_zero, LiteralInterval.space,
      List.length_nil, List.append_nil, List.map_nil, List.replicate_zero, List.nil_append,
      Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.sub_self] using hr

def polynomial : Polynomial := Polynomial.add LiteralInterval.polynomial [0, 4, 2]

theorem runtime_le (positive : Bool) (start count middle written n : Nat) (h : start + count + middle + written ≤ n) :
    runtime positive start count middle written ≤ polynomial.eval n := by
  have hs := LiteralInterval.runtime_le positive start count written n (by omega)
  have hm := Nat.mul_le_mul (show count ≤ n by omega) (show 2 * middle + 4 ≤ 2 * n + 4 by omega)
  have hp : Polynomial.eval [0, 4, 2] n = n * (2 * n + 4) := by simp [Polynomial.eval, Nat.add_comm, Nat.mul_comm]
  rw [runtime, polynomial, Polynomial.eval_add, hp]
  omega

theorem run_blank_tail (positive : Bool) (count middle start : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime positive start count middle word.length ∧ ∃ actual,
      steps (machine positive) ⟨.running (machine positive).start, RemoteAdd.inputTape count middle start word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (FramedFor.inputTape middle (start + count) (word ++ LiteralInterval.bits positive start count) 0 (innerFrame count left) []) := by
  obtain ⟨k, hk, ht⟩ := run positive count middle start word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine positive)
    (RemoteAdd.input_blank_tail _ _ _ _ (LiteralInterval.space positive start count + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (FramedFor.input_blank_tail _ _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.RemoteLiteralInterval
