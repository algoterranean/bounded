import PNP.Complexity.InstanceRegister
import PNP.TM.StartBackup

/-!
# Raw canonical initialization with a retained simulated start state

The 1025-state machine saves the second header, backs up the entire input,
validates the complete instance, and installs the physical tape window and
head-position register. On success the saved unary value is exactly `M.start`.
It remains outside the protected master source on both parser outcomes.

This initializes storage. Navigation to that field and loading a decoded
next-state value into it are separate operations, not implemented here.
-/

namespace PNP.Complexity.InstanceStart

open PNP.Strings PNP.TM UniversalBoundedNP

def machine : TM 1025 := seq StartBackup.machine InstanceRegister.preparedMachine

theorem description_start (input rest : BitString) (M : EffNTM n)
    (hp : parseMachine input = some (⟨n, M⟩, rest)) :
    RetainedStart.parse input = some M.start.val := by
  rw [← parseMachine_reconstruct input ⟨n, M⟩ rest hp]
  simp [RetainedStart.parse, encodeMachine, List.append_assoc, PrefixCode.parseNat_encodeNat]

theorem parsed_start (input bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse input = some ((⟨n, M⟩, bits, clock), [])) :
    RetainedStart.parse input = some M.start.val := by
  obtain ⟨⟨M', rest⟩, hm, ht⟩ := Option.bind_eq_some_iff.mp ((InstanceSyntax.parse_spec input (⟨n, M⟩, bits, clock)).mpr hp)
  obtain ⟨⟨bits', clock'⟩, _, he⟩ := Option.bind_eq_some_iff.mp ht
  cases Option.some.inj he
  exact description_start input rest M hm

theorem missing_start_rejects (input : BitString) (hp : RetainedStart.parse input = none) :
    InstanceSyntax.parse input = none := by
  cases hs : InstanceSyntax.parse input with
  | none => rfl
  | some value =>
    obtain ⟨⟨n, M⟩, bits, clock⟩ := value
    have ht := parsed_start input bits clock M ((InstanceSyntax.parse_spec input (⟨n, M⟩, bits, clock)).mp hs)
    rw [hp] at ht
    cases ht

def resultTape (input : BitString) : Tape :=
  match RetainedStart.parse input with
  | none => RetainedStart.resultTape input
  | some start => InstanceRegister.resultTape input (StartBackup.sourceFrame input start)

/-- Complete syntax recognition and initialization, on every raw binary input. -/
theorem run (input : BitString) :
    ∃ k, k ≤ 153000 * (input.length + 5) * (input.length + 5) * (input.length + 5) ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (InstanceSyntax.parse input).isSome then .accept else .reject), resultTape input⟩ := by
  obtain ⟨i, hi, ht⟩ := StartBackup.run input
  have hq := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (show input.length + 2 ≤ input.length + 5 by omega))
    (show input.length + 2 ≤ input.length + 5 by omega)
  have hc := Nat.mul_le_mul_left (16 * (input.length + 5) * (input.length + 5))
    (show 1 ≤ input.length + 5 by omega)
  simp only [Nat.mul_one] at hc
  cases hp : RetainedStart.parse input with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StartBackup.resultTape] at ht
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject StartBackup.machine InstanceRegister.preparedMachine _ _ i ht
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.mul_assoc] at hi hq hc ⊢; omega
    · simpa only [resultTape, hp, missing_start_rejects input hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using hu
  | some start =>
    simp only [hp, Option.isSome_some, ↓reduceIte, StartBackup.resultTape] at ht
    obtain ⟨j, hj, hu⟩ := InstanceRegister.prepared_run input (StartBackup.sourceFrame input start)
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs StartBackup.machine InstanceRegister.preparedMachine _ _ _ i j
      (if (InstanceSyntax.parse input).isSome then .accept else .reject) ht hu
    refine ⟨k, ?_, by simpa only [resultTape, hp] using hv⟩
    simp only [Nat.mul_assoc] at hi hq hc hj ⊢; omega

def timePolynomial : Polynomial := [19125000, 11475000, 2295000, 153000]

theorem timePolynomial_eval (length : Nat) :
    Polynomial.eval timePolynomial length = 153000 * (length + 5) * (length + 5) * (length + 5) := by
  simp only [timePolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero,
    Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem polynomial_run (input : BitString) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (InstanceSyntax.parse input).isSome then .accept else .reject), resultTape input⟩ := by
  simpa only [timePolynomial_eval] using run input

theorem result_success (input bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse input = some ((⟨n, M⟩, bits, clock), [])) :
    resultTape input = RegisteredWindow.outputTape bits clock
      (InstanceSyntax.descriptionFrame input (StartBackup.sourceFrame input M.start.val)) := by
  rw [resultTape, parsed_start input bits clock M hp]
  exact InstanceRegister.result_success input bits clock ⟨n, M⟩ _ hp

theorem parsed_run (input bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse input = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted .accept, RegisteredWindow.outputTape bits clock
          (InstanceSyntax.descriptionFrame input (StartBackup.sourceFrame input M.start.val))⟩ := by
  obtain ⟨k, hk, ht⟩ := polynomial_run input
  exact ⟨k, hk, by simpa only [(InstanceSyntax.parse_spec input (⟨n, M⟩, bits, clock)).mpr hp,
    Option.isSome_some, ↓reduceIte, result_success input bits clock M hp] using ht⟩

/-- Once both headers are present, all later outcomes retain their value and
    the complete original word, even when a malformed table or tail rejects. -/
theorem preserves_start (input : BitString) (start : Nat) (hp : RetainedStart.parse input = some start) :
    ∃ k before, k ≤ Polynomial.eval timePolynomial input.length ∧
      (steps machine (initConfig machine input) k).IsHalted ∧
      (steps machine (initConfig machine input) k).tape.left = before ++ .mark ::
        ((input.map bitToSymbol).reverse ++ .mark :: (List.replicate start .one ++ [.mark])) := by
  obtain ⟨k, hk, ht⟩ := polynomial_run input
  obtain ⟨before, hb⟩ := InstanceRegister.result_preserves_older input (StartBackup.sourceFrame input start)
  refine ⟨k, before, hk, ?_, ?_⟩
  · rw [ht]; exact ⟨_, rfl⟩
  · simpa only [ht, resultTape, hp, StartBackup.sourceFrame, RetainedStart.stateFrame] using hb

def controlFrame (encoded bits : BitString) (clock start : Nat) : List Symbol :=
  RegisteredWindow.frame bits clock (InstanceSyntax.descriptionFrame encoded (StartBackup.sourceFrame encoded start))

def semanticTape (encoded bits : BitString) (clock start : Nat) : Tape :=
  TapeWindow.tape bits clock (controlFrame encoded bits clock start) []

/-- The head register still represents the standard initial window; the saved
    state is part of its protected exterior, including when the clock is zero. -/
theorem parsed_represents (encoded bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ k, k ≤ Polynomial.eval timePolynomial encoded.length ∧
      (steps machine (initConfig machine encoded) k).state = .halted .accept ∧
      WindowRegister.Represents (2 * clock + 1) (controlFrame encoded bits clock M.start.val)
        (controlFrame encoded bits clock M.start.val) (semanticTape encoded bits clock M.start.val)
        (steps machine (initConfig machine encoded) k).tape := by
  obtain ⟨k, hk, ht⟩ := parsed_run encoded bits clock M hp
  refine ⟨k, hk, by rw [ht], ?_⟩
  rw [ht]
  exact WindowRegister.initial bits clock (controlFrame encoded bits clock M.start.val)
    (controlFrame encoded bits clock M.start.val) []

theorem accepts_iff (input : BitString) :
    (∃ k, (steps machine (initConfig machine input) k).state = .halted .accept) ↔
      ∃ value, instanceCode.parse input = some (value, []) := by
  obtain ⟨k, _, ht⟩ := polynomial_run input
  have hspec : (InstanceSyntax.parse input).isSome = true ↔ ∃ value, instanceCode.parse input = some (value, []) := by
    rw [Option.isSome_iff_exists]
    exact exists_congr (fun value => InstanceSyntax.parse_spec input value)
  rw [← hspec]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : (InstanceSyntax.parse input).isSome = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have he := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at he
      cases he
  · intro h
    exact ⟨k, by simpa only [h] using congrArg Config.state ht⟩

theorem polynomial_time : polyTime machine := by
  refine ⟨timePolynomial, ?_⟩
  intro input
  obtain ⟨k, hk, ht⟩ := polynomial_run input
  have hh : (steps machine (initConfig machine input) k).IsHalted := by rw [ht]; exact ⟨_, rfl⟩
  change (steps machine (initConfig machine input) (Polynomial.eval timePolynomial input.length)).IsHalted
  rw [show Polynomial.eval timePolynomial input.length = k + (Polynomial.eval timePolynomial input.length - k) by omega,
    steps_add, steps_of_halted hh]
  exact hh

end PNP.Complexity.InstanceStart
