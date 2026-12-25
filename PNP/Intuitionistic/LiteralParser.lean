import PNP.Intuitionistic.AssignmentLookup
import PNP.TM.LiteralToken
import PNP.PrefixCode

/-! Actual preparation and unary-token lookup for the frozen SAT syntax.
Setup computes the length from the assignment counter; lookup obtains j
from formula bits and clears its temporary register before returning.
This is a parser component, not a complete single-assignment checker. -/
namespace PNP.Intuitionistic.SATArithmetic.LiteralParser

open PNP.TM PNP.TM.Tape PNP.Strings

theorem setup {a width : Nat} (ha : 1 ≤ a) (hw : a < 2 ^ width) (tail : List Symbol) :
    ∃ t, t ≤ 2 * width * width + 14 * width + 19 ∧
      steps LiteralSetup.machine ⟨.running LiteralSetup.machine.start,
        BinaryCounter.layout (BinaryCounter.bits a width) [] tail⟩ t =
        ⟨.halted .accept, AssignmentLookup.inputTape a width 0 [] (.mark :: tail)⟩ := by
  obtain ⟨i, hi, hr⟩ := AssignmentWord.length_run ha hw tail
  obtain ⟨t, ht, hs⟩ := seq_bounded_runs AssignmentLength.machine LiteralSetup.seed _ _ _ i
    (2 * AssignmentWord.payloadLength a + 7) .accept hr
    (LiteralSetup.seed_run (AssignmentWord.payloadLength a) ((BinaryCounter.bits a width).map bitToSymbol ++ .mark :: tail))
  have hl := bitLength_le_of_lt_pow hw
  exact ⟨t, by unfold AssignmentWord.payloadLength at ht; omega, hs⟩

def cursor (a width : Nat) (before : BitString) (index : Nat) (source : List Symbol) : Tape :=
  LiteralIndex.cursor (BinaryCounter.bits a width) before (AssignmentWord.payloadLength a) index source

theorem token (polarity : Bool) {a width : Nat} (hw : a < 2 ^ width) (j : Nat)
    (before : BitString) (later : List Symbol) :
    ∃ t output, t ≤ LiteralToken.time width before.length (AssignmentWord.payloadLength a) j ∧
      steps (LiteralToken.machine polarity) ⟨.running (LiteralToken.machine polarity).start,
        cursor a width before 0 (List.replicate j .one ++ .zero :: later)⟩ t =
        ⟨.halted (if j < AssignmentWord.payloadLength a ∧
          LiteralTrue (if polarity then 3 else 4) a (AssignmentWord.payloadLength a) j
          then .accept else .reject), output⟩ ∧
      TapeEquiv output (cursor a width (before ++ PrefixCode.encodeNat j) 0 later) := by
  have hl := bitLength_le_of_lt_pow hw
  obtain ⟨t, output, ht, hr, he⟩ := LiteralToken.run polarity a width (AssignmentWord.payloadLength a) j
    (by unfold AssignmentWord.payloadLength; omega) before later
  have hb : a / 2 ^ (AssignmentWord.payloadLength a - j - 1) % 2 = 0 ∨
      a / 2 ^ (AssignmentWord.payloadLength a - j - 1) % 2 = 1 := by omega
  refine ⟨t, output, ht, ?_, ?_⟩
  · cases polarity <;> rcases hb with hb | hb <;> simpa [cursor, LiteralTrue, hb] using hr
  · simpa only [cursor, PrefixCode.encodeNat, List.append_assoc] using he

/-- A successful parse of an arbitrary binary suffix supplies the exact
token consumed by the TM. The bound derives j from that suffix's length. -/
theorem parsed (polarity : Bool) {a width j bound : Nat} (hw : a < 2 ^ width)
    (before source rest : BitString) (hp : PrefixCode.parseNat source = some (j, rest))
    (hwidth : width ≤ bound) (hbefore : before.length ≤ bound) (hsource : source.length ≤ bound)
    (later : List Symbol) :
    ∃ t output, t ≤ 100 * (bound + 1) * (bound + 1) ∧
      steps (LiteralToken.machine polarity) ⟨.running (LiteralToken.machine polarity).start,
        cursor a width before 0 (source.map bitToSymbol ++ later)⟩ t =
        ⟨.halted (if j < AssignmentWord.payloadLength a ∧
          LiteralTrue (if polarity then 3 else 4) a (AssignmentWord.payloadLength a) j
          then .accept else .reject), output⟩ ∧
      TapeEquiv output (cursor a width (before ++ PrefixCode.encodeNat j) 0 (rest.map bitToSymbol ++ later)) := by
  have heq := PrefixCode.parseNat_reconstruct source j rest hp
  have hlen := congrArg List.length heq
  simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
  have hl := bitLength_le_of_lt_pow hw
  obtain ⟨t, output, ht, hr, he⟩ := token polarity hw j before (rest.map bitToSymbol ++ later)
  refine ⟨t, output, Nat.le_trans ht (LiteralToken.time_bound hwidth hbefore
    (by unfold AssignmentWord.payloadLength; omega) (by omega)), ?_, he⟩
  rw [← heq]
  simpa only [PrefixCode.encodeNat, List.map_append, List.map_replicate, List.map_cons,
    List.map_nil, bitToSymbol, List.append_assoc, List.cons_append, List.nil_append] using hr

/-- Missing the zero terminator is rejected by the token reader. This
contract exposes its spent workspace; full-parser abort cleanup is separate. -/
theorem unterminated (polarity : Bool) (a width : Nat) (before source : BitString)
    (hp : PrefixCode.parseNat source = none) (later : List Symbol) :
    ∃ t, t ≤ LiteralIndex.time before.length width (AssignmentWord.payloadLength a) 0 source.length ∧
      steps (LiteralToken.machine polarity) ⟨.running (LiteralToken.machine polarity).start,
        cursor a width before 0 (source.map bitToSymbol ++ .mark :: later)⟩ t =
        ⟨.halted .reject, cursor a width (before ++ source) source.length (.mark :: later)⟩ := by
  have he := (PrefixCode.parseNat_none_iff source).mp hp
  obtain ⟨i, hi, hr⟩ := LiteralIndex.run source.length (BinaryCounter.bits a width) before
    (AssignmentWord.payloadLength a) 0 .mark (Or.inr (Or.inl rfl)) later
  simp only [Nat.zero_add, reduceCtorEq, ↓reduceIte, BinaryCounter.bits_length] at hi hr
  obtain ⟨j, hj, hs⟩ := seq_bounded_reject LiteralIndex.machine LiteralToken.seek _ _ i hr
  obtain ⟨t, ht, hf⟩ := seq_bounded_reject LiteralToken.prepare
    (WithCleanup.machine (LiteralLookup.machine polarity) LiteralToken.cleanup) _ _ j hs
  refine ⟨t, by omega, ?_⟩
  have hm := congrArg (List.map bitToSymbol) he
  simp only [List.map_replicate, bitToSymbol] at hm
  rw [hm]
  simpa only [cursor, ← he] using hf

end PNP.Intuitionistic.SATArithmetic.LiteralParser
