import PNP.Intuitionistic.SelectorWriter
import PNP.TM.RemoteUnaryAppend

/-! Emit consecutive literals with either fixed sign. The interval length and
starting index are unary tape data. This 37-state stream is used to construct
source templates, before the selector compiler is invoked. -/

namespace PNP.Intuitionistic.SATArithmetic.LiteralInterval

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.Problems

def machine (positive : Bool) : TM 37 := FramedFor.machine (LiteralStep.body positive)
def bits (positive : Bool) (start count : Nat) : BitString := FramedFor.output (LiteralStep.body positive) start count
def space (positive : Bool) (start count : Nat) : Nat := count + (bits positive start count).length
def runtime (positive : Bool) (start count written : Nat) : Nat :=
  count * (LiteralStep.runtime (start + count) (written + (bits positive start count).length) + 2 * count + 4) + 2

theorem bits_zero (positive : Bool) (start : Nat) : bits positive start 0 = [] := rfl
theorem bits_succ (positive : Bool) (start count : Nat) :
    bits positive start (count + 1) = CNFEncoding.literal ⟨start, positive⟩ ++ bits positive (start + 1) count := rfl

theorem bits_add (positive : Bool) (start a b : Nat) :
    bits positive start (a + b) = bits positive start a ++ bits positive (start + a) b := by
  induction a generalizing start with
  | zero => simp [bits_zero]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega, bits_succ, ih, bits_succ]
      simp only [List.append_assoc, Nat.add_left_comm, Nat.add_comm]

theorem bits_succ_last (positive : Bool) (start count : Nat) :
    bits positive start (count + 1) = bits positive start count ++ CNFEncoding.literal ⟨start + count, positive⟩ := by
  rw [bits_add, bits_succ, bits_zero, List.append_nil]

theorem bits_list (positive : Bool) (start count : Nat) :
    bits positive start count = CNFEncoding.literals ((List.range count).map fun j => ⟨start + j, positive⟩) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      simp only [bits_succ, List.range_succ_eq_map, List.map_cons, List.map_map, CNFEncoding.literals,
        Nat.add_zero, Function.comp_def]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        congrArg (CNFEncoding.literal ⟨start, positive⟩ ++ ·) (ih (start + 1))

theorem bits_length (positive : Bool) (start count : Nat) :
    (bits positive start count).length = (SelectorWriter.literals start count).length := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp only [bits_succ, SelectorWriter.literals_succ, List.length_append, CNFEncoding.literal_length, ih]

theorem bits_length_mono (positive : Bool) (start a b : Nat) (h : a ≤ b) :
    (bits positive start a).length ≤ (bits positive start b).length := by
  have he : b = a + (b - a) := by omega
  rw [he, bits_add, List.length_append]
  omega

theorem space_mono (positive : Bool) (start a b : Nat) (h : a ≤ b) :
    space positive start a ≤ space positive start b := by
  have hl := bits_length_mono positive start a b h
  simp only [space]
  omega

theorem space_succ (positive : Bool) (start count : Nat) :
    space positive start (count + 1) = space positive start count + (start + count + 4) := by
  simp only [space, bits_succ_last, List.length_append, CNFEncoding.literal_length]
  omega

theorem run (positive : Bool) (count start : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime positive start count word.length ∧
      steps (machine positive) ⟨.running (machine positive).start,
        FramedFor.inputTape count start word (space positive start count + spare + 1) left right⟩ k =
        ⟨.halted .accept, layout (start + count) (word ++ bits positive start count) (spare + 1)
          (innerFrame count left) right⟩ := by
  have hr := FramedFor.run (LiteralStep.body positive) count start word spare left right
  simpa only [FramedFor.space, FramedFor.iterationBound, show (LiteralStep.body positive).stride = 1 from rfl,
    show (LiteralStep.body positive).runtime = LiteralStep.runtime from rfl, Nat.mul_one, bits, space, runtime] using hr

def polynomial : Polynomial := SelectorWriter.polynomial

theorem runtime_le (positive : Bool) (start count written n : Nat) (h : start + count + written ≤ n) :
    runtime positive start count written ≤ polynomial.eval n := by
  have hs := SelectorWriter.runtime_le start count written n h
  change count * (LiteralStep.runtime (start + count) (written + (bits positive start count).length) + 2 * count + 4) + 2 ≤ _
  rw [bits_length]
  simp only [SelectorWriter.runtime, FramedFor.iterationBound,
    show (LiteralStep.body true).stride = 1 from rfl,
    show (LiteralStep.body true).runtime = LiteralStep.runtime from rfl, Nat.mul_one] at hs
  exact Nat.le_trans (Nat.le_add_right _ _) hs

theorem run_blank_tail (positive : Bool) (count start : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime positive start count word.length ∧ ∃ actual,
      steps (machine positive) ⟨.running (machine positive).start, FramedFor.inputTape count start word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout (start + count) (word ++ bits positive start count) 0 (innerFrame count left) []) := by
  obtain ⟨k, hk, ht⟩ := run positive count start word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine positive)
    (FramedFor.input_blank_tail _ _ _ (space positive start count + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.LiteralInterval
