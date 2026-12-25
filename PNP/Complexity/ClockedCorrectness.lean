import PNP.Complexity.UniversalBoundedNP
import PNP.Complexity.ClassP
import PNP.FiniteStrings

/-!
# A concrete, coded correctness target for polynomial-time deciders

A candidate contains an actual deterministic TM and a polynomial clock. Its
finite correctness test requires the machine to have halted within that clock,
as well as to agree with a supplied executable language test. A running machine
does not count as a correct rejection.

The resulting natural-number statement `∃ code, ∀ bound, passesThrough ...`
is equivalent to membership in the existing `inP`. Its negation is equivalent
to totality of an explicit staged counterexample search. Specializing the
language test to universal bounded acceptance fixes a concrete semantic target.

This module does not yet construct formulas of arithmetic or prove their
representability. The later `UniversalTarget` module uses the proved
NP-completeness theorem to equate this particular language's membership in P
with P = NP. Natural-number codes use the existing computable decoder, with
no assertion of efficient decoding.
-/

namespace PNP.Complexity.ClockedCorrectness

open PNP.Strings PNP.TM PNP.TM.Encoding PNP.Problems

abbrev Program := (Σ n, TM n) × Polynomial

def encodeProgram (program : Program) : Nat :=
  pairCode (tmEncode program.1) (listCode program.2)

/-- Malformed table entries use the existing decoder's rejecting defaults.
    Every successful result is still a concrete TM; all genuine TMs occur. -/
def decodeProgram (code : Nat) : Option Program := do
  let (machine, clock) := unpairCode code
  let machine ← tmDecode' machine
  pure (machine, listDecode clock)

theorem decodeProgram_encodeProgram (program : Program) :
    decodeProgram (encodeProgram program) = some program := by
  simp [decodeProgram, encodeProgram, unpairCode_pairCode,
    tmDecode'_tmEncode, listDecode_listCode]

def agreesAt (test : BitString → Bool) (program : Program) (input : BitString) : Bool :=
  let state := (steps program.1.2 (initConfig program.1.2 input)
    (Polynomial.eval program.2 input.length)).state
  state.isHalted && (state.isAccept == test input)

private theorem halted_iff (c : Config n) : c.state.isHalted = true ↔ c.IsHalted := by
  cases hs : c.state <;> simp [Config.IsHalted, hs, MachineState.isHalted]

private theorem accept_at_clock (M : TM n) (input : BitString) (clock : Nat)
    (h : haltsIn M input clock) :
    accepts M input ↔ (steps M (initConfig M input) clock).state.isAccept = true := by
  obtain ⟨stop, hs⟩ := h
  cases stop with
  | accept =>
      simp only [hs, MachineState.isAccept, iff_true]
      exact ⟨clock, hs⟩
  | reject =>
      simp only [hs, MachineState.isAccept, Bool.false_eq_true, iff_false]
      rintro ⟨k, hk⟩
      exact not_accept_and_reject M input k clock hk hs

private theorem bool_agreement (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

theorem agreesAt_spec (test : BitString → Bool) (program : Program) (input : BitString) :
    agreesAt test program input = true ↔
      haltsIn program.1.2 input (Polynomial.eval program.2 input.length) ∧
      (accepts program.1.2 input ↔ test input = true) := by
  simp only [agreesAt, Bool.and_eq_true, bool_agreement, halted_iff]
  constructor
  · rintro ⟨hh, ha⟩
    exact ⟨hh, (accept_at_clock _ _ _ hh).trans ha⟩
  · rintro ⟨hh, ha⟩
    exact ⟨hh, (accept_at_clock _ _ _ hh).symm.trans ha⟩

theorem exists_program_correct_iff_inP (test : BitString → Bool) :
    (∃ program, ∀ input, agreesAt test program input = true) ↔
      inP (fun input => test input = true) := by
  constructor
  · rintro ⟨⟨⟨n, M⟩, p⟩, hp⟩
    refine ⟨n, M, ?_, p, ?_⟩
    · intro input
      have h := (agreesAt_spec test (⟨n, M⟩, p) input).mp (hp input)
      exact ⟨⟨Polynomial.eval p input.length, h.1⟩, h.2⟩
    · intro input
      exact ((agreesAt_spec test (⟨n, M⟩, p) input).mp (hp input)).1
  · rintro ⟨n, M, hd, p, ht⟩
    refine ⟨(⟨n, M⟩, p), ?_⟩
    intro input
    exact (agreesAt_spec test (⟨n, M⟩, p) input).mpr ⟨ht input, (hd input).2⟩

def agreesCode (test : BitString → Bool) (code : Nat) (input : BitString) : Bool :=
  match decodeProgram code with
  | some program => agreesAt test program input
  | none => false

theorem exists_code_correct_iff_inP (test : BitString → Bool) :
    (∃ code, ∀ input, agreesCode test code input = true) ↔
      inP (fun input => test input = true) := by
  rw [← exists_program_correct_iff_inP]
  constructor
  · rintro ⟨code, h⟩
    cases hd : decodeProgram code with
    | none => have hh := h []; simp [agreesCode, hd] at hh
    | some program => exact ⟨program, fun input => by simpa [agreesCode, hd] using h input⟩
  · rintro ⟨program, h⟩
    exact ⟨encodeProgram program, fun input => by
      simpa [agreesCode, decodeProgram_encodeProgram] using h input⟩

def passesThrough (test : BitString → Bool) (code bound : Nat) : Bool :=
  (stringsThrough bound).all (agreesCode test code)

theorem passesThrough_spec (test : BitString → Bool) (code bound : Nat) :
    passesThrough test code bound = true ↔
      ∀ input, input.length ≤ bound → agreesCode test code input = true := by
  simp [passesThrough, List.all_eq_true, mem_stringsThrough]

theorem all_bounds_iff (test : BitString → Bool) (code : Nat) :
    (∀ bound, passesThrough test code bound = true) ↔
      ∀ input, agreesCode test code input = true := by
  constructor
  · intro h input
    exact (passesThrough_spec test code input.length).mp (h input.length) input (Nat.le_refl _)
  · intro h bound
    exact (passesThrough_spec test code bound).mpr (fun input _ => h input)

/-- A semantic `∃ Nat, ∀ Nat` target with a concrete executable matrix. -/
def HasPolynomialDecider (test : BitString → Bool) : Prop :=
  ∃ code, ∀ bound, passesThrough test code bound = true

def EveryCandidateFails (test : BitString → Bool) : Prop :=
  ∀ code, ∃ bound, passesThrough test code bound = false

theorem hasPolynomialDecider_iff_inP (test : BitString → Bool) :
    HasPolynomialDecider test ↔ inP (fun input => test input = true) := by
  simp only [HasPolynomialDecider, all_bounds_iff, exists_code_correct_iff_inP]

theorem everyCandidateFails_iff_not_inP (test : BitString → Bool) :
    EveryCandidateFails test ↔ ¬ inP (fun input => test input = true) := by
  classical
  rw [← hasPolynomialDecider_iff_inP]
  simp [EveryCandidateFails, HasPolynomialDecider]

/-- An actual bounded search: each stage terminates even if this candidate
    is globally correct. `none` asserts only that this stage found no failure. -/
def counterexampleThrough (test : BitString → Bool) (code bound : Nat) : Option BitString :=
  (stringsThrough bound).find? fun input => !(agreesCode test code input)

theorem counterexampleThrough_none (test : BitString → Bool) (code bound : Nat) :
    counterexampleThrough test code bound = none ↔ passesThrough test code bound = true := by
  simp [counterexampleThrough, passesThrough, List.all_eq_true]

theorem counterexampleThrough_sound {test : BitString → Bool} {code bound : Nat}
    {input : BitString} (h : counterexampleThrough test code bound = some input) :
    input.length ≤ bound ∧ agreesCode test code input = false := by
  exact ⟨(mem_stringsThrough input bound).mp (List.mem_of_find?_eq_some h),
    by simpa using List.find?_some h⟩

/-- Separation is exactly eventual success of the staged search for every
    candidate. No rate of success is supplied by this equivalence. -/
theorem everyCandidateFails_iff_search_total (test : BitString → Bool) :
    EveryCandidateFails test ↔
      ∀ code, ∃ bound input, counterexampleThrough test code bound = some input := by
  constructor
  · intro h code
    obtain ⟨bound, hb⟩ := h code
    cases hs : counterexampleThrough test code bound with
    | none => have ht := (counterexampleThrough_none test code bound).mp hs; simp [hb] at ht
    | some input => exact ⟨bound, input, hs⟩
  · intro h code
    obtain ⟨bound, input, hs⟩ := h code
    refine ⟨bound, ?_⟩
    cases hb : passesThrough test code bound with
    | false => rfl
    | true => have ht := (counterexampleThrough_none test code bound).mpr hb; simp [hs] at ht

theorem universal_hasPolynomialDecider_iff :
    HasPolynomialDecider UniversalBoundedNP.decide ↔ inP UniversalBoundedNP.language :=
  hasPolynomialDecider_iff_inP _

theorem universal_everyCandidateFails_iff :
    EveryCandidateFails UniversalBoundedNP.decide ↔ ¬ inP UniversalBoundedNP.language :=
  everyCandidateFails_iff_not_inP _

end PNP.Complexity.ClockedCorrectness
