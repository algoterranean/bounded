import PNP.Intuitionistic.SelectorWriter
import PNP.TM.FramedSubtract
import PNP.TM.RemoteUnaryAppend

/-! Emit the selector clause and restore its starting selector index. This
65-state machine connects the output loop to actual source-preserving
subtraction. It returns at the inner anchor, ready to establish a guard's
separate literal register. No source count is supplied through finite control. -/

namespace PNP.Intuitionistic.SATArithmetic.SelectorRestore

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.TM.Tape PNP.Complexity

def tail : TM 18 := seq outward FramedSubtract.machine
def machine : TM 65 := seq SelectorWriter.machine tail

def runtime (base count written : Nat) : Nat :=
  SelectorWriter.runtime base count written + count + 2 +
    FramedSubtract.runtime count base (written + (SelectorWriter.clause base count).length)

theorem run (count base : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime base count word.length ∧
      steps machine
        ⟨.running machine.start, FramedFor.inputTape count base word
          (SelectorWriter.space base count + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout base (word ++ SelectorWriter.clause base count)
          (spare + count + 1) (innerFrame count leftFrame) rightFrame⟩ := by
  let output := word ++ SelectorWriter.clause base count
  obtain ⟨a, ha, ht⟩ := SelectorWriter.run count base word spare leftFrame rightFrame
  obtain ⟨b, hb, hu⟩ := FramedSubtract.run count base output spare leftFrame rightFrame
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs outward FramedSubtract.machine _ _ _ (count + 2) b .accept
    (outward_run count (base + count) output (spare + 1) leftFrame rightFrame) hu
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs SelectorWriter.machine tail _ _ _ a c .accept ht hv
  refine ⟨k, ?_, hr⟩
  simp only [runtime, output, List.length_append] at *
  omega

def polynomial : Polynomial := [18, 85, 78, 22, 2]

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = SelectorWriter.polynomial.eval n + n * (4 * n * n + 20 * n + 21) + n + 4 := by
  simp only [polynomial, SelectorWriter.polynomial, Polynomial.eval,
    Nat.mul_add, Nat.mul_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem runtime_le (base count written n : Nat) (h : base + count + written ≤ n) :
    runtime base count written ≤ polynomial.eval n := by
  have hw := SelectorWriter.runtime_le base count written n h
  have hl := SelectorWriter.output_length_le base count written n h
  have hlength : written + (SelectorWriter.clause base count).length ≤ n * n + 4 * n + 2 := by
    simp only [SelectorWriter.clause, List.length_append, List.length_cons, List.length_nil] at *
    omega
  have hp := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2 * base + 4 * count + 4 * (written + (SelectorWriter.clause base count).length) + 13 ≤
      4 * n * n + 20 * n + 21 by
      simp only [Nat.mul_assoc]
      omega)
  rw [runtime, FramedSubtract.runtime, polynomial_eval]
  omega

theorem run_blank_tail (count base n : Nat) (word : BitString) (leftFrame : List Symbol)
    (h : base + count + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start, FramedFor.inputTape count base word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout base (word ++ SelectorWriter.clause base count) 0 (innerFrame count leftFrame) []) := by
  obtain ⟨k, hk, ht⟩ := run count base word 0 leftFrame []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (FramedFor.input_blank_tail count base word (SelectorWriter.space base count + 0 + 1) leftFrame).symm ht
  exact ⟨k, Nat.le_trans hk (runtime_le base count word.length n h), actual, ha,
    he.trans (layout_blank_tail _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.SelectorRestore
