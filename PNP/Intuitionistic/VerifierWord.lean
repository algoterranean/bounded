import PNP.Intuitionistic.ParserSemantics
import PNP.Intuitionistic.BlockInput

/-! Connect the finite parser on the original formula bits to the numeric
row-coded verifier. Every reachable row is shown to fit the fixed radix;
no validity or state-size guard is silently dropped. -/
namespace PNP.Intuitionistic.SATArithmetic.VerifierWord

open PNP.Strings

theorem next_valid {n m a digit : Nat} {s t : ParserState} (hs : s.Valid n)
    (hr : parserNext m a digit s = some t) : t.Valid (n + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
  have hmul : s.allOK * s.clauseOK ≤ 1 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul h4 h3
  have hseen : nextSeen s.index s.seen ≤ s.seen + 1 := by unfold nextSeen; split <;> omega
  have hclause : nextClause s.mode a m s.index s.clauseOK ≤ 1 := by unfold nextClause; split <;> omega
  unfold parserNext at hr
  split at hr
  all_goals try split at hr
  all_goals cases hr
  all_goals dsimp only [ParserState.Valid, literalState]; omega

theorem valid_mono {small large : Nat} {s : ParserState} (hs : s.Valid small) (h : small ≤ large) :
    s.Valid large := by unfold ParserState.Valid at *; omega

theorem run_valid {n m a : Nat} {s t : ParserState} (hs : s.Valid n) (bits : BitString)
    (hr : VerifierToken.run m a s bits = some t) : t.Valid (n + bits.length) := by
  induction bits generalizing n s with
  | nil =>
      have he : s = t := Option.some.inj hr
      subst t
      simpa using hs
  | cons b rest ih =>
      cases hn : parserNext m a (if b then 1 else 0) s with
      | none => simp only [VerifierToken.run, hn, Option.bind_none, reduceCtorEq] at hr
      | some next =>
          have hnext := next_valid hs hn
          have ht := ih hnext (by simpa only [VerifierToken.run, hn, Option.bind_some] using hr)
          simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using ht

theorem initial_valid : ParserState.initial.Valid 0 := by decide

theorem word_get (x n i : Nat) (hi : i < n) :
    (BlockInput.inputWord x n)[i]'(by rw [BlockInput.inputWord_length]; exact hi) =
      (x / 2 ^ (n - i - 1) % 2 == 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => simp [BlockInput.inputWord]
      | succ i => simpa [BlockInput.inputWord] using ih i (by omega)

theorem word_take_succ (x n i : Nat) (hi : i < n) :
    (BlockInput.inputWord x n).take (i + 1) =
      (BlockInput.inputWord x n).take i ++ [(x / 2 ^ (n - i - 1) % 2 == 1)] := by
  rw [List.take_succ_eq_append_getElem (by rw [BlockInput.inputWord_length]; exact hi), word_get x n i hi]

theorem digit (x k : Nat) : (if x / 2 ^ k % 2 == 1 then 1 else 0) = x / 2 ^ k % 2 := by
  have h : x / 2 ^ k % 2 = 0 ∨ x / 2 ^ k % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem code_next {n m a digit : Nat} {s : ParserState} (hs : s.Valid n) (hd : digit ≤ 1) :
    parserCodeNext n m a digit (s.code n) = (parserNext m a digit s).map (ParserState.code n) := by
  simp only [parserCodeNext, ParserState.decode_code hs, hs, hd, and_self, eq_self, ↓reduceIte]

theorem run_prefix (x a n m i : Nat) (hi : i ≤ n) :
    runParser x a n m i =
      (VerifierToken.run m a ParserState.initial ((BlockInput.inputWord x n).take i)).map (ParserState.code n) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [runParser, ih (by omega), word_take_succ x n i (by omega), VerifierToken.run_append]
      cases hr : VerifierToken.run m a ParserState.initial ((BlockInput.inputWord x n).take i) with
      | none => rfl
      | some s =>
          have hlen : ((BlockInput.inputWord x n).take i).length = i := by
            simp only [List.length_take, BlockInput.inputWord_length, Nat.min_eq_left (show i ≤ n by omega)]
          have hv := run_valid initial_valid _ hr
          rw [hlen, Nat.zero_add] at hv
          have hvalid := valid_mono hv (show i ≤ n by omega)
          have hc := code_next (m := m) (a := a) (digit := x / 2 ^ (n - i - 1) % 2) hvalid (by omega)
          simp only [Option.map_some, Option.bind_some, hc, VerifierToken.run, digit]
          cases parserNext m a (x / 2 ^ (n - i - 1) % 2) s <;> rfl

theorem final_code {n : Nat} {s : ParserState} (hs : s.Valid n) :
    finalCheck n (s.code n) = ParserSemantics.success (some s) := by
  have hf : (ParserState.final s.seen).Valid n := by
    simp only [ParserState.Valid, ParserState.final]; have := hs.2.2.1; omega
  apply Bool.eq_iff_iff.mpr
  simp only [finalCheck, ParserState.decode_code hs, ParserSemantics.success, decide_eq_true_eq,
    hs.2.2.1, true_and]
  exact ⟨ParserState.code_inj hs hf, congrArg (ParserState.code n)⟩

theorem runCheck_eq (x a n m : Nat) :
    runCheck x a n m = ParserSemantics.accepts m a 0 false true false (BlockInput.inputWord x n) := by
  have hp := run_prefix x a n m n (by omega)
  have htake : (BlockInput.inputWord x n).take n = BlockInput.inputWord x n := by
    simpa only [BlockInput.inputWord_length] using (List.take_length (l := BlockInput.inputWord x n))
  rw [htake] at hp
  unfold runCheck
  rw [hp]
  change (match (VerifierToken.run m a ParserState.initial (BlockInput.inputWord x n)).map (ParserState.code n) with
    | none => false
    | some row => finalCheck n row) = ParserSemantics.success (VerifierToken.run m a ParserState.initial (BlockInput.inputWord x n))
  cases hr : VerifierToken.run m a ParserState.initial (BlockInput.inputWord x n) with
  | none => rfl
  | some s =>
      have hs := run_valid initial_valid _ hr
      simp only [Nat.zero_add, BlockInput.inputWord_length] at hs
      exact final_code hs

end PNP.Intuitionistic.SATArithmetic.VerifierWord
