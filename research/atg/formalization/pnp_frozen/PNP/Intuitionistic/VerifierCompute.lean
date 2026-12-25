import PNP.Intuitionistic.VerifierCourse

/-! A finite executable checker for the arithmetic verifier's exact language.
No machine compilation or machine running-time bound is asserted here. -/
namespace PNP.Intuitionistic.SATArithmetic

def ParserState.decode (n row : Nat) : ParserState :=
  let B := n + 8
  ⟨row % B, row / B % B, row / B / B % B, row / B / B / B % B,
    row / B / B / B / B % B, row / B / B / B / B / B⟩

theorem ParserState.decode_code {n : Nat} {s : ParserState} (hs : s.Valid n) :
    ParserState.decode n (s.code n) = s := by
  have ⟨h0, h1, h2, h3, h4, _⟩ := hs
  have hp : 0 < n + 8 := by omega
  have h0' : s.mode < n + 8 := by omega
  have h1' : s.index < n + 8 := by omega
  have h2' : s.seen < n + 8 := by omega
  have h3' : s.clauseOK < n + 8 := by omega
  have h4' : s.allOK < n + 8 := by omega
  simp only [ParserState.decode, ParserState.code, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h0', Nat.div_eq_of_lt h1',
    Nat.div_eq_of_lt h2', Nat.div_eq_of_lt h3', Nat.div_eq_of_lt h4', Nat.zero_add,
    Nat.mod_eq_of_lt h0', Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2',
    Nat.mod_eq_of_lt h3', Nat.mod_eq_of_lt h4']

def parserCodeNext (n m a digit before : Nat) : Option Nat :=
  let s := ParserState.decode n before
  if s.Valid n ∧ before = s.code n ∧ digit ≤ 1 then
    (parserNext m a digit s).map (ParserState.code n)
  else none

theorem parserStep_iff_next (n m a digit before after : Nat) :
    ParserStep n m a digit before after ↔ parserCodeNext n m a digit before = some after := by
  constructor
  · rintro ⟨s, hs, rfl, hd, hn⟩
    simpa only [parserCodeNext, ParserState.decode_code hs, hs, hd, and_self,
      eq_self, ↓reduceIte] using hn
  · intro hnext
    dsimp only [parserCodeNext] at hnext
    split at hnext
    · rename_i h
      exact ⟨_, h.1, h.2.1, h.2.2, hnext⟩
    · cases hnext

def runParser (x a n m : Nat) : Nat → Option Nat
  | 0 => some (ParserState.initial.code n)
  | i + 1 => (runParser x a n m i).bind (parserCodeNext n m a (x / 2 ^ (n - i - 1) % 2))

private theorem runParser_trace (x a n m length last : Nat) :
    runParser x a n m length = some last ↔
      ∃ trace : Nat → Nat, trace 0 = ParserState.initial.code n ∧ trace length = last ∧
        ∀ i, i < length → ParserStep n m a (x / 2 ^ (n - i - 1) % 2) (trace i) (trace (i + 1)) := by
  induction length generalizing last with
  | zero =>
      constructor
      · intro h
        have he : ParserState.initial.code n = last := Option.some.inj h
        exact ⟨fun _ => last, he.symm, rfl, by intro i hi; omega⟩
      · rintro ⟨trace, hf, hl, _⟩
        exact congrArg some (hf.symm.trans hl)
  | succ length ih =>
      constructor
      · intro h
        cases hr : runParser x a n m length with
        | none => simp [runParser, hr] at h
        | some before =>
            have hs : ParserStep n m a (x / 2 ^ (n - length - 1) % 2) before last := by
              apply (parserStep_iff_next _ _ _ _ _ _).mpr
              simpa only [runParser, hr, Option.bind_some] using h
            obtain ⟨trace, hf, hl, ht⟩ := (ih before).mp hr
            refine ⟨fun i => if i = length + 1 then last else trace i, ?_, by simp, ?_⟩
            · simpa using hf
            · intro i hi
              by_cases he : i = length
              · subst i
                simpa only [if_neg (show length ≠ length + 1 by omega), ↓reduceIte, hl] using hs
              · simpa only [if_neg (show i ≠ length + 1 by omega),
                  if_neg (show i + 1 ≠ length + 1 by omega)] using ht i (by omega)
      · rintro ⟨trace, hf, hl, ht⟩
        have hr := (ih (trace length)).mpr ⟨trace, hf, rfl, fun i hi => ht i (by omega)⟩
        have hs := (parserStep_iff_next _ _ _ _ _ _).mp (ht length (by omega))
        rw [hl] at hs
        simpa only [runParser, hr, Option.bind_some] using hs

def finalCheck (n row : Nat) : Bool :=
  let seen := (ParserState.decode n row).seen
  decide (seen ≤ n ∧ row = (ParserState.final seen).code n)

theorem finalCheck_iff (n row : Nat) : finalCheck n row = true ↔
    ∃ seen, seen ≤ n ∧ row = (ParserState.final seen).code n := by
  simp only [finalCheck, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨seen, hs, rfl⟩
    have hv : (ParserState.final seen).Valid n := by simp [ParserState.final, ParserState.Valid, hs]
    rw [ParserState.decode_code hv]
    exact ⟨hs, rfl⟩

def runCheck (x a n m : Nat) : Bool :=
  match runParser x a n m n with
  | none => false
  | some row => finalCheck n row

theorem runCheck_iff (x a n m : Nat) : runCheck x a n m = true ↔ ParserRun x a n m := by
  unfold runCheck
  cases hrun : runParser x a n m n with
  | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨trace, hf, ⟨seen, hs, hl⟩, ht⟩
      have he := (runParser_trace x a n m n (trace n)).mpr ⟨trace, hf, rfl, ht⟩
      rw [hrun] at he
      cases he
  | some row =>
      rw [finalCheck_iff]
      constructor
      · rintro ⟨seen, hs, he⟩
        obtain ⟨trace, hf, hl, ht⟩ := (runParser_trace x a n m n row).mp hrun
        exact ⟨trace, hf, ⟨seen, hs, hl.trans he⟩, ht⟩
      · rintro ⟨trace, hf, ⟨seen, hs, hl⟩, ht⟩
        have he := (runParser_trace x a n m n (trace n)).mpr ⟨trace, hf, rfl, ht⟩
        rw [hrun] at he
        exact ⟨seen, hs, (Option.some.inj he).trans hl⟩

def verify (x a : Nat) : Bool :=
  let n := bitLength x - 1
  let m := bitLength a - 1
  decide (1 ≤ x ∧ 1 ≤ a ∧ 2 ≤ n ∧ m ≤ n) && runCheck x a n m

theorem verify_iff (x a : Nat) : verify x a = true ↔ Verified x a := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, runCheck_iff]
  constructor
  · rintro ⟨⟨hx, ha, hn, hm⟩, hr⟩
    have hxl : bitLength x - 1 + 1 = bitLength x := by
      simp [bitLength, show x ≠ 0 by omega]
    have hal : bitLength a - 1 + 1 = bitLength a := by
      simp [bitLength, show a ≠ 0 by omega]
    exact ⟨hx, ha, _, _, hxl, hal, hn, hm, hr⟩
  · rintro ⟨hx, ha, n, m, hn, hm, h2, hmn, hr⟩
    have hn' : n = bitLength x - 1 := by omega
    have hm' : m = bitLength a - 1 := by omega
    subst n; subst m
    exact ⟨⟨hx, ha, h2, hmn⟩, hr⟩

theorem verifier_compute (x a : ATerm) (ρ : NEnv) :
    (verifier x a).truth ρ ↔ verify (x.eval ρ) (a.eval ρ) = true :=
  (verifier_truth x a ρ).trans (verify_iff _ _).symm

end PNP.Intuitionistic.SATArithmetic
