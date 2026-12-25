import PNP.Intuitionistic.IntroductionWriter
import PNP.TM.FramedIncrement

/-! One iteration of first-occurrence normalization: write the current
tautology, increment the tape-stored index, and return to the register anchor.
This 64-state body is reused by a tape-controlled outer loop. -/

namespace PNP.Intuitionistic.SATArithmetic.IntroductionStep

open PNP.Strings PNP.TM PNP.TM.FramedOutput

def machine : TM 64 := seq IntroductionWriter.machine FramedIncrement.machine

def runtime (index written : Nat) : Nat :=
  6 * index * index + 4 * index * written + 62 * index + 18 * written + 127

theorem runtime_mono {i j a b : Nat} (hi : i ≤ j) (ha : a ≤ b) :
    runtime i a ≤ runtime j b := by
  have hii := Nat.mul_le_mul hi hi
  have hia := Nat.mul_le_mul hi ha
  simp only [runtime, Nat.mul_assoc]
  omega

/-- Output grows by `2*index+8` cells and the register by one. A final blank
    remains available for the suffix shifter, before the arbitrary frame. -/
theorem run (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ runtime index word.length ∧
      steps machine
        ⟨.running machine.start, layout index word (2 * index + 9 + spare + 1) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout (index + 1) (word ++ IntroductionWriter.clause index)
          (spare + 1) leftFrame rightFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := IntroductionWriter.run index word (spare + 2) leftFrame rightFrame
  obtain ⟨j, hj, hu⟩ := FramedIncrement.run index (word ++ IntroductionWriter.clause index)
    spare leftFrame rightFrame
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs IntroductionWriter.machine FramedIncrement.machine
    _ _ _ i j .accept ht hu
  refine ⟨k, ?_, ?_⟩
  · have htime : IntroductionWriter.runtime index word.length +
        (2 * index + 2 * (word ++ IntroductionWriter.clause index).length + 9) =
        runtime index word.length := by
      simp only [List.length_append, IntroductionWriter.clause_length,
        IntroductionWriter.runtime, runtime, Nat.mul_add]
      omega
    omega
  · have hcapacity : 2 * index + 8 + (spare + 2) = 2 * index + 9 + spare + 1 := by omega
    rwa [hcapacity] at hr

end PNP.Intuitionistic.SATArithmetic.IntroductionStep
