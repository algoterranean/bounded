import PNP.Intuitionistic.VerifierCompute
import PNP.PrefixCode

/-! Token-sized consequences of the frozen bit-by-bit parser transition.
These equations group transitions; they introduce no alternative grammar. -/
namespace PNP.Intuitionistic.SATArithmetic.VerifierToken

open PNP.Strings

def run (m a : Nat) (s : ParserState) : BitString → Option ParserState
  | [] => some s
  | b :: rest => (parserNext m a (if b then 1 else 0) s).bind (fun next => run m a next rest)

theorem run_append (m a : Nat) (s : ParserState) (first second : BitString) :
    run m a s (first ++ second) = (run m a s first).bind (fun next => run m a next second) := by
  induction first generalizing s with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.cons_append, run]
      cases h : parserNext m a (if b then 1 else 0) s <;> simp only [Option.bind_none, Option.bind_some, ih]

theorem ones (polarity : Bool) (m a count index seen clause all : Nat) :
    run m a ⟨if polarity then 3 else 4, index, seen, clause, all, 1⟩ (List.replicate count true) =
      some ⟨if polarity then 3 else 4, index + count, seen, clause, all, 1⟩ := by
  induction count generalizing index with
  | zero => simp only [List.replicate_zero, run, Nat.add_zero]
  | succ count ih =>
      cases polarity <;>
        simpa only [List.replicate_succ, run, parserNext, ↓reduceIte, Option.bind_some,
          Nat.add_assoc, Nat.add_comm 1 count] using ih (index + 1)

theorem unary (polarity : Bool) (m a count index seen clause all : Nat) :
    run m a ⟨if polarity then 3 else 4, index, seen, clause, all, 1⟩ (PrefixCode.encodeNat count) =
      if index + count ≤ seen ∧ index + count < m then
        some ⟨0, 0, nextSeen (index + count) seen,
          nextClause (if polarity then 3 else 4) a m (index + count) clause, all, 1⟩
      else none := by
  rw [PrefixCode.encodeNat, run_append, ones]
  cases polarity <;> by_cases h : index + count ≤ seen ∧ index + count < m <;>
    simp [run, parserNext, literalState, h]

def tag (polarity : Bool) : BitString := if polarity then [false, true] else [true, false]

theorem literal (polarity : Bool) (m a index seen clause all openClause : Nat) :
    run m a ⟨0, 0, seen, clause, all, openClause⟩ (tag polarity ++ PrefixCode.encodeNat index) =
      if index ≤ seen ∧ index < m then
        some ⟨0, 0, nextSeen index seen, nextClause (if polarity then 3 else 4) a m index clause, all, 1⟩
      else none := by
  cases polarity with
  | false => simpa only [Nat.zero_add] using unary false m a index 0 seen clause all
  | true => simpa only [Nat.zero_add] using unary true m a index 0 seen clause all

theorem endClause (m a seen clause all openClause : Nat) :
    run m a ⟨0, 0, seen, clause, all, openClause⟩ [false, false] =
      some ⟨0, 0, seen, 0, all * clause, 0⟩ := rfl

theorem finish (m a seen clause all openClause : Nat) :
    run m a ⟨0, 0, seen, clause, all, openClause⟩ [true, true] =
      if openClause = 0 then some ⟨5, 0, seen, clause, all, 0⟩ else none := by
  by_cases h : openClause = 0 <;> simp [run, parserNext, h]

theorem afterFinish (m a seen clause all : Nat) (b : Bool) (rest : BitString) :
    run m a ⟨5, 0, seen, clause, all, 0⟩ (b :: rest) = none := by
  cases b <;> rfl

end PNP.Intuitionistic.SATArithmetic.VerifierToken
