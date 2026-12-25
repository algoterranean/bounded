import PNP.Intuitionistic.SATSearch
import PNP.TM.AssignmentLength
import PNP.TM.IndexedBitRead

/-! The actual assignment tape uses a fixed-width little-endian counter.
These theorems identify its highest one as the word sentinel and connect
physical lookup to the exact arithmetic literal bit. Padding does not
change the assignment payload length. -/
namespace PNP.Intuitionistic.SATArithmetic.AssignmentWord

open PNP.TM PNP.TM.Tape

def payloadLength (a : Nat) : Nat := bitLength a - 1

theorem sentinel_quotient {a : Nat} (ha : 1 ≤ a) : a / 2 ^ payloadLength a = 1 := by
  have ha0 : a ≠ 0 := by omega
  have hlo : 2 ^ payloadLength a ≤ a := by
    simpa [payloadLength, bitLength, ha0] using Nat.log2_self_le ha0
  have hlen : payloadLength a + 1 = bitLength a := by simp [payloadLength, bitLength, ha0]
  have hhi := lt_two_pow_bitLength a
  rw [← hlen, Nat.pow_succ] at hhi
  exact Nat.div_eq_of_lt_le (by simpa using hlo) (by omega)

theorem decompose {a width : Nat} (ha : 1 ≤ a) (hw : a < 2 ^ width) :
    BinaryCounter.bits a width =
      AssignmentLength.padded (BinaryCounter.bits a (payloadLength a)) (width - bitLength a) := by
  have hl := bitLength_le_of_lt_pow hw
  have hp : payloadLength a + 1 = bitLength a := by
    simp [payloadLength, bitLength, show a ≠ 0 by omega]
  have he : width = payloadLength a + (width - bitLength a + 1) := by omega
  conv => lhs; rw [he, BinaryCounter.bits_append]
  rw [sentinel_quotient ha]
  simp [BinaryCounter.bits, BinaryCounter.bits_zero, AssignmentLength.padded]

theorem length_time_bound {a width : Nat} (ha : a < 2 ^ width) :
    AssignmentLength.time width (payloadLength a) ≤ 2 * width * width + 12 * width + 12 := by
  have hl := bitLength_le_of_lt_pow ha
  have hp : payloadLength a ≤ width := by unfold payloadLength; omega
  have hm := Nat.mul_le_mul hp hp
  have hm' := Nat.mul_le_mul_left 2 hm
  simp only [AssignmentLength.time, Nat.mul_add, Nat.mul_assoc]
  rw [Nat.mul_left_comm (payloadLength a) 2]
  omega

/-- Starting on the actual assignment-number field, allocate the unary
payload length, restore its sentinel, and preserve the formula tail. -/
theorem length_run {a width : Nat} (ha : 1 ≤ a) (hw : a < 2 ^ width) (tail : List Symbol) :
    ∃ t, t ≤ 2 * width * width + 12 * width + 12 ∧
      steps AssignmentLength.machine ⟨.running AssignmentLength.machine.start,
        BinaryCounter.layout (BinaryCounter.bits a width) [] tail⟩ t =
        ⟨.halted .accept, BinaryCounter.layout (BinaryCounter.bits a width)
          (RetainedStart.stateFrame (payloadLength a)) tail⟩ := by
  obtain ⟨t, ht, hr⟩ := AssignmentLength.run_positive
    (BinaryCounter.bits a (payloadLength a)) (width - bitLength a) tail
  simp only [BinaryCounter.bits_length] at ht hr
  have hl := bitLength_le_of_lt_pow hw
  have hp : payloadLength a + 1 = bitLength a := by
    simp [payloadLength, bitLength, show a ≠ 0 by omega]
  have he : payloadLength a + (width - bitLength a) + 1 = width := by omega
  rw [he] at ht
  simp only [AssignmentLength.outputTape, BinaryCounter.bits_length, ← decompose ha hw] at hr
  exact ⟨t, Nat.le_trans ht (length_time_bound hw), hr⟩

def roundTrip : TM 30 := seq AssignmentLength.machine AssignmentLength.clearMachine

/-- This actual scratch-allocating routine tests assignment positivity and
then erases its temporary register. Its output is physically identical to
the input, although the zipper can retain explicit exterior blank cells. -/
theorem round_trip (a width : Nat) (hw : a < 2 ^ width) (tail : List Symbol) :
    ∃ t output, t ≤ 2 * width * width + 14 * width + 15 ∧
      steps roundTrip ⟨.running roundTrip.start, BinaryCounter.layout (BinaryCounter.bits a width) [] tail⟩ t =
        ⟨.halted (if a = 0 then .reject else .accept), output⟩ ∧
      TapeEquiv output (BinaryCounter.layout (BinaryCounter.bits a width) [] tail) := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨t, ht, hr⟩ := AssignmentLength.run_zero width tail
    obtain ⟨k, hk, he⟩ := seq_bounded_reject AssignmentLength.machine AssignmentLength.clearMachine _ _ t hr
    refine ⟨k, BinaryCounter.layout (BinaryCounter.bits 0 width) [] tail, by omega, ?_, ?_⟩
    · simpa [BinaryCounter.bits_zero] using he
    · exact TapeEquiv.refl _
  · obtain ⟨t, ht, hr⟩ := length_run (show 1 ≤ a by omega) hw tail
    have hc := AssignmentLength.clear_run (payloadLength a)
      ((BinaryCounter.bits a width).map bitToSymbol ++ .mark :: tail)
    obtain ⟨k, hk, he⟩ := seq_bounded_runs AssignmentLength.machine AssignmentLength.clearMachine
      _ _ _ t (2 * payloadLength a + 3) .accept hr hc
    have hl := bitLength_le_of_lt_pow hw
    refine ⟨k, _, ?_, by simpa [ha] using he, AssignmentLength.cleared_equiv _ _⟩
    unfold payloadLength at hk
    omega

/-- For the literal index j the physical little-endian offset is m-j-1.
The unary offset must be prepared on tape; its construction is not hidden
in this lookup theorem. Both literal polarities restore the entire tape. -/
theorem literal_read (polarity : Bool) {a width j : Nat} (hw : a < 2 ^ width)
    (hj : j < payloadLength a) (older tail : List Symbol) :
    let off := payloadLength a - j - 1
    ∃ t, t ≤ IndexedBitRead.time off ∧
      steps (IndexedBitRead.machine polarity)
        ⟨.running (IndexedBitRead.machine polarity).start,
          CountedAccess.layout off 0 older ((BinaryCounter.bits a width).map bitToSymbol ++ tail)⟩ t =
        ⟨.halted (if LiteralTrue (if polarity then 3 else 4) a (payloadLength a) j
          then .accept else .reject),
          CountedAccess.layout off 0 older ((BinaryCounter.bits a width).map bitToSymbol ++ tail)⟩ := by
  dsimp only
  have hl := bitLength_le_of_lt_pow hw
  have hoff : payloadLength a - j - 1 < width := by unfold payloadLength at *; omega
  obtain ⟨t, ht, hr⟩ := IndexedBitRead.read_bits polarity a width (payloadLength a - j - 1) hoff older tail
  have hb : a / 2 ^ (payloadLength a - j - 1) % 2 = 0 ∨
      a / 2 ^ (payloadLength a - j - 1) % 2 = 1 := by omega
  refine ⟨t, ht, ?_⟩
  cases polarity <;> rcases hb with hb | hb <;> simpa [LiteralTrue, hb] using hr

end PNP.Intuitionistic.SATArithmetic.AssignmentWord
