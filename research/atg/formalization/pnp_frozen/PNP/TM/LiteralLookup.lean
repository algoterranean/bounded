import PNP.TM.LiteralWorkspaceReset
import PNP.TM.WithCleanup
import PNP.TM.IndexedBitRead

/-! A 231-state literal lookup with on-tape unary length m and index j.
It computes m-j-1, rejects j>=m, tests the selected bit's polarity, and
restores the entire input tape on every well-formed register layout.
Building the two unary input fields from the formula remains separate. -/
namespace PNP.TM.LiteralLookup

open OffsetCounter

def test (polarity : Bool) : TM 197 := seq LiteralOffset.machine (IndexedBitRead.machine polarity)
def machine (polarity : Bool) : TM 231 := WithCleanup.machine (test polarity) LiteralWorkspaceReset.machine

def time (length index : Nat) : Nat :=
  LiteralOffset.time length index + IndexedBitRead.time length + LiteralWorkspaceReset.time length index

theorem read_time_mono {index length : Nat} (h : index ≤ length) :
    IndexedBitRead.time index ≤ IndexedBitRead.time length := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 10 h) h
  unfold IndexedBitRead.time
  omega

theorem cleanup_failure (length index : Nat) (older data : List Symbol) (hi : length ≤ index) :
    ∃ t, t ≤ LiteralWorkspaceReset.time length index ∧
      steps LiteralWorkspaceReset.machine ⟨.running LiteralWorkspaceReset.machine.start,
        LiteralOffset.failureTape length index older data⟩ t =
        ⟨.halted .accept, layout 0 index 0 length older data⟩ := by
  cases length with
  | zero =>
      simpa only [LiteralOffset.failureTape, ↓reduceIte, Nat.zero_add] using
        LiteralWorkspaceReset.run 0 index 0 0 older data
  | succ length =>
      have hc : length + 1 + (index - (length + 1)) = index := by omega
      simpa only [LiteralOffset.failureTape, Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero, hc] using
        LiteralWorkspaceReset.run (length + 1) (index - (length + 1)) (length + 1) 0 older data

/-- Range validation precedes the bit read. In particular an invalid j
cannot succeed by reading the assignment sentinel or an exterior cell. -/
theorem run (polarity : Bool) (length index a width : Nat) (hl : length ≤ width)
    (older tail : List Symbol) :
    ∃ t, t ≤ time length index ∧
      steps (machine polarity) ⟨.running (machine polarity).start,
        layout 0 index 0 length older ((BinaryCounter.bits a width).map bitToSymbol ++ tail)⟩ t =
        ⟨.halted (if index < length ∧ (a / 2 ^ (length - index - 1) % 2 == 1) = polarity
          then .accept else .reject),
          layout 0 index 0 length older ((BinaryCounter.bits a width).map bitToSymbol ++ tail)⟩ := by
  let data := (BinaryCounter.bits a width).map bitToSymbol ++ tail
  by_cases hi : index < length
  · obtain ⟨i, hi', hr⟩ := LiteralOffset.valid length index older data hi
    obtain ⟨j, hj, hs⟩ := IndexedBitRead.read_bits polarity a width (length - index - 1) (by omega)
      (PositionRegister.frame (index + 1) (OffsetCounter.requests 0 index older)) tail
    obtain ⟨k, hk, ht⟩ := seq_bounded_runs LiteralOffset.machine (IndexedBitRead.machine polarity)
      _ _ _ i j _ hr hs
    obtain ⟨c, hc, he⟩ := LiteralWorkspaceReset.run 0 index (index + 1) (length - index - 1) older data
    have hcap : index + 1 + (length - index - 1) = length := by omega
    simp only [Nat.zero_add, hcap] at hc he
    obtain ⟨t, ht', hout⟩ := WithCleanup.run (test polarity) LiteralWorkspaceReset.machine
      _ _ _ k c _ ht he
    refine ⟨t, ?_, ?_⟩
    · have hb := read_time_mono (show length - index - 1 ≤ length by omega)
      unfold time
      omega
    · simpa only [hi, true_and] using hout
  · obtain ⟨i, hi', hr⟩ := LiteralOffset.invalid length index older data (by omega)
    obtain ⟨j, hj, hs⟩ := seq_bounded_reject LiteralOffset.machine (IndexedBitRead.machine polarity) _ _ i hr
    obtain ⟨c, hc, he⟩ := cleanup_failure length index older data (by omega)
    obtain ⟨t, ht, hout⟩ := WithCleanup.run (test polarity) LiteralWorkspaceReset.machine _ _ _ j c .reject hs he
    exact ⟨t, by unfold time; omega, by simpa only [hi, false_and, ↓reduceIte] using hout⟩

theorem time_mono {length index width : Nat} (hl : length ≤ width) (hi : index ≤ width) :
    time length index ≤ time width width := by
  have ho := Nat.mul_le_mul (show index + 1 ≤ width + 1 by omega)
    (show 4 * (index + length) + 12 ≤ 4 * (width + width) + 12 by omega)
  have hp := Nat.mul_le_mul (show length + 1 ≤ width + 1 by omega)
    (show 2 * length + 5 ≤ 2 * width + 5 by omega)
  have hq := Nat.mul_le_mul (show index + 1 ≤ width + 1 by omega)
    (show 2 * (length + index) + 7 ≤ 2 * (width + width) + 7 by omega)
  have hr := read_time_mono hl
  unfold time LiteralOffset.time LiteralWorkspaceReset.time
  omega

theorem time_bound {length index width : Nat} (hl : length ≤ width) (hi : index ≤ width) :
    time length index ≤ 64 * (width + 1) * (width + 1) := by
  apply Nat.le_trans (time_mono hl hi)
  simp only [time, LiteralOffset.time, IndexedBitRead.time, LiteralWorkspaceReset.time,
    Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  simp only [Nat.mul_assoc, Nat.mul_left_comm width]
  omega

end PNP.TM.LiteralLookup
