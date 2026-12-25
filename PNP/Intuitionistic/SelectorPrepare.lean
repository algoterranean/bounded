import PNP.Intuitionistic.SelectorRestore
import PNP.TM.FramedSeed

/-! Connect selector generation to the guard writer's two-register layout.
The 76-state machine emits the selector clause, restores its base, inserts an
empty literal register, and returns at the selector anchor. The separate
source count remains in the left frame. Loading each actual source literal
and traversing its term remain responsibilities of the enclosing controller. -/

namespace PNP.Intuitionistic.SATArithmetic.SelectorPrepare

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.TM.Tape PNP.Complexity

def machine : TM 76 := seq SelectorRestore.machine FramedSeed.machine

def runtime (base count written : Nat) : Nat :=
  SelectorRestore.runtime base count written + 2 * base +
    2 * (written + (SelectorWriter.clause base count).length) + 8

theorem run (count base : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime base count word.length ∧
      steps machine
        ⟨.running machine.start, FramedFor.inputTape count base word
          (SelectorWriter.space base count + spare + 2) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, FramedFor.inputTape base 0 (word ++ SelectorWriter.clause base count)
          (spare + count + 1) (innerFrame count leftFrame) rightFrame⟩ := by
  obtain ⟨a, ha, ht⟩ := SelectorRestore.run count base word (spare + 1) leftFrame rightFrame
  have hcapacity : spare + 1 + count + 1 = spare + count + 2 := by omega
  rw [hcapacity] at ht
  obtain ⟨b, hb, hu⟩ := FramedSeed.run base (word ++ SelectorWriter.clause base count)
    (spare + count) (innerFrame count leftFrame) rightFrame
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs SelectorRestore.machine FramedSeed.machine _ _ _ a b .accept ht hu
  refine ⟨k, ?_, ?_⟩
  · simp only [runtime, List.length_append] at *
    omega
  · simpa only [Nat.add_assoc] using hr

def polynomial : Polynomial := [30, 95, 80, 22, 2]

theorem polynomial_eval (n : Nat) :
    polynomial.eval n = SelectorRestore.polynomial.eval n + 2 * n * n + 10 * n + 12 := by
  simp only [polynomial, SelectorRestore.polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem runtime_le (base count written n : Nat) (h : base + count + written ≤ n) :
    runtime base count written ≤ polynomial.eval n := by
  have ht := SelectorRestore.runtime_le base count written n h
  have hl := SelectorWriter.output_length_le base count written n h
  rw [runtime, polynomial_eval]
  simp only [SelectorWriter.clause, List.length_append, List.length_cons, List.length_nil, Nat.mul_assoc]
  omega

theorem run_blank_tail (count base n : Nat) (word : BitString) (leftFrame : List Symbol)
    (h : base + count + word.length ≤ n) :
    ∃ k, k ≤ polynomial.eval n ∧ ∃ actual,
      steps machine ⟨.running machine.start, FramedFor.inputTape count base word 0 leftFrame []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (FramedFor.inputTape base 0 (word ++ SelectorWriter.clause base count) 0 (innerFrame count leftFrame) []) := by
  obtain ⟨k, hk, ht⟩ := run count base word 0 leftFrame []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (FramedFor.input_blank_tail count base word (SelectorWriter.space base count + 0 + 2) leftFrame).symm ht
  exact ⟨k, Nat.le_trans hk (runtime_le base count word.length n h), actual, ha,
    he.trans (FramedFor.input_blank_tail _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.SelectorPrepare
