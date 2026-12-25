import PNP.Intuitionistic.LiteralWriter
import PNP.TM.FramedIncrement
import PNP.TM.FramedFor

/-! A concrete 32-state loop body: append a literal of a fixed sign,
increment the tape-stored index, and restore the register anchor. -/

namespace PNP.Intuitionistic.SATArithmetic.LiteralStep

open PNP.Strings PNP.TM PNP.TM.FramedOutput

def machine (positive : Bool) : TM 32 := seq (LiteralWriter.machine positive) FramedIncrement.machine

def runtime (index written : Nat) : Nat :=
  2 * index * index + 2 * index * written + 20 * index + 8 * written + 39

theorem runtime_mono {i j a b : Nat} (hi : i ≤ j) (ha : a ≤ b) :
    runtime i a ≤ runtime j b := by
  have hii := Nat.mul_le_mul hi hi
  have hia := Nat.mul_le_mul hi ha
  simp only [runtime, Nat.mul_assoc]
  omega

theorem run (positive : Bool) (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧
      steps (machine positive)
        ⟨.running (machine positive).start, layout index word (index + 4 + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (index + 1) (word ++ CNFEncoding.literal ⟨index, positive⟩)
          (spare + 1) leftFrame rightFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := LiteralWriter.run positive index word (spare + 2) leftFrame rightFrame
  obtain ⟨j, hj, hu⟩ := FramedIncrement.run index (word ++ CNFEncoding.literal ⟨index, positive⟩)
    spare leftFrame rightFrame
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (LiteralWriter.machine positive) FramedIncrement.machine
    _ _ _ i j .accept ht hu
  refine ⟨k, ?_, ?_⟩
  · have htime : LiteralWriter.runtime index word.length +
        (2 * index + 2 * (word ++ CNFEncoding.literal ⟨index, positive⟩).length + 9) =
        runtime index word.length := by
      simp only [List.length_append, CNFEncoding.literal_length,
        LiteralWriter.runtime, runtime, Nat.mul_add, Nat.add_mul,
        Nat.mul_left_comm, Nat.mul_comm]
      simp only [Nat.reduceMul, ← Nat.mul_assoc]
      omega
    omega
  · have hcapacity : index + 3 + (spare + 2) = index + 4 + spare + 1 := by omega
    rwa [hcapacity] at hr

def body (positive : Bool) : FramedFor.Body 32 where
  machine := machine positive
  emit := fun index => CNFEncoding.literal ⟨index, positive⟩
  runtime := runtime
  runtime_mono := runtime_mono
  run := by
    intro index word spare leftFrame rightFrame
    simpa [CNFEncoding.literal_length, Nat.add_assoc] using run positive index word spare leftFrame rightFrame

end PNP.Intuitionistic.SATArithmetic.LiteralStep
