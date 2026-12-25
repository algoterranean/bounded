import PNP.Intuitionistic.AssignmentWord
import PNP.TM.LiteralLookup

/-! Connect the complete on-tape offset/test/restoration routine to the
frozen arithmetic literal predicate. The two unary fields contain |a|-1
and j, not a precomputed offset. Their construction from the input and
the parser's separate j<=seen guard remain implementation obligations. -/
namespace PNP.Intuitionistic.SATArithmetic.AssignmentLookup

open PNP.TM

def inputTape (a width j : Nat) (older tail : List Symbol) : Tape :=
  OffsetCounter.layout 0 j 0 (AssignmentWord.payloadLength a) older
    ((BinaryCounter.bits a width).map bitToSymbol ++ tail)

theorem run (polarity : Bool) {a width : Nat} (hw : a < 2 ^ width) (j : Nat)
    (older tail : List Symbol) :
    ∃ t, t ≤ LiteralLookup.time (AssignmentWord.payloadLength a) j ∧
      steps (LiteralLookup.machine polarity)
        ⟨.running (LiteralLookup.machine polarity).start, inputTape a width j older tail⟩ t =
        ⟨.halted (if j < AssignmentWord.payloadLength a ∧
          LiteralTrue (if polarity then 3 else 4) a (AssignmentWord.payloadLength a) j
          then .accept else .reject), inputTape a width j older tail⟩ := by
  have hl := bitLength_le_of_lt_pow hw
  have hp : AssignmentWord.payloadLength a ≤ width := by unfold AssignmentWord.payloadLength; omega
  obtain ⟨t, ht, hr⟩ := LiteralLookup.run polarity (AssignmentWord.payloadLength a) j a width hp older tail
  have hb : a / 2 ^ (AssignmentWord.payloadLength a - j - 1) % 2 = 0 ∨
      a / 2 ^ (AssignmentWord.payloadLength a - j - 1) % 2 = 1 := by omega
  refine ⟨t, ht, ?_⟩
  cases polarity <;> rcases hb with hb | hb <;> simpa [inputTape, LiteralTrue, hb] using hr

/-- Uniform quadratic bound when the parsed unary literal index fits the
input width. The index may be out of the assignment's payload range. -/
theorem bounded_run (polarity : Bool) {a width j : Nat} (hw : a < 2 ^ width) (hj : j ≤ width)
    (older tail : List Symbol) :
    ∃ t, t ≤ 64 * (width + 1) * (width + 1) ∧
      steps (LiteralLookup.machine polarity)
        ⟨.running (LiteralLookup.machine polarity).start, inputTape a width j older tail⟩ t =
        ⟨.halted (if j < AssignmentWord.payloadLength a ∧
          LiteralTrue (if polarity then 3 else 4) a (AssignmentWord.payloadLength a) j
          then .accept else .reject), inputTape a width j older tail⟩ := by
  have hl := bitLength_le_of_lt_pow hw
  obtain ⟨t, ht, hr⟩ := run polarity hw j older tail
  exact ⟨t, Nat.le_trans ht (LiteralLookup.time_bound (by unfold AssignmentWord.payloadLength; omega) hj), hr⟩

theorem valid (polarity : Bool) {a width j : Nat} (hw : a < 2 ^ width)
    (hj : j < AssignmentWord.payloadLength a) (older tail : List Symbol) :
    ∃ t, t ≤ 64 * (width + 1) * (width + 1) ∧
      steps (LiteralLookup.machine polarity)
        ⟨.running (LiteralLookup.machine polarity).start, inputTape a width j older tail⟩ t =
        ⟨.halted (if LiteralTrue (if polarity then 3 else 4) a (AssignmentWord.payloadLength a) j
          then .accept else .reject), inputTape a width j older tail⟩ := by
  have hl := bitLength_le_of_lt_pow hw
  have hjw : j ≤ width := by unfold AssignmentWord.payloadLength at hj; omega
  simpa only [hj, true_and] using bounded_run polarity hw hjw older tail

theorem invalid (polarity : Bool) {a width : Nat} (hw : a < 2 ^ width) (j : Nat)
    (hj : AssignmentWord.payloadLength a ≤ j) (older tail : List Symbol) :
    ∃ t, t ≤ LiteralLookup.time (AssignmentWord.payloadLength a) j ∧
      steps (LiteralLookup.machine polarity)
        ⟨.running (LiteralLookup.machine polarity).start, inputTape a width j older tail⟩ t =
        ⟨.halted .reject, inputTape a width j older tail⟩ := by
  simpa only [show ¬ j < AssignmentWord.payloadLength a by omega, false_and, ↓reduceIte] using
    run polarity hw j older tail

end PNP.Intuitionistic.SATArithmetic.AssignmentLookup
