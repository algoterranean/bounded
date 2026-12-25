import PNP.Complexity.InstanceSyntax
import PNP.Complexity.WindowReplay
import PNP.TM.SavedWindow

/-!
# Raw canonical parsing followed by faithful tape-window initialization

The fixed 918-state TM rejects malformed instances and initializes an
isolated simulation tape for every well-formed instance, retaining a unary
clock and the complete master input. Its bound includes the actual transport
from the parser exit. The output is connected to bounded replay semantics;
extracting/storing the start state and implementing the universal replay
controller remain separate tasks.
-/

namespace PNP.Complexity.InstanceWindow

open PNP.Strings PNP.TM UniversalBoundedNP

def machine : TM 918 := seq InstanceSyntax.machine SavedWindow.machine

def resultTape (input : BitString) (older : List Symbol) : Tape :=
  match InstanceSyntax.parse input with
  | none => InstanceSyntax.resultTape input older
  | some (_, bits, clock) => TapeWindow.tape bits clock
      (SavedWindow.frame bits clock (InstanceSyntax.descriptionFrame input older)) []

theorem run (input : BitString) :
    ∃ k, k ≤ 152000 * (input.length + 5) * (input.length + 5) * (input.length + 5) ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (InstanceSyntax.parse input).isSome then .accept else .reject),
          resultTape input (InputStateBound.sourceFrame input)⟩ := by
  obtain ⟨i, hi, ht⟩ := InstanceSyntax.run input
  cases hp : InstanceSyntax.parse input with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject InstanceSyntax.machine SavedWindow.machine _ _ i ht
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.mul_assoc] at hi ⊢; omega
    · simpa only [resultTape, hp] using hu
  | some value =>
    obtain ⟨M, bits, clock⟩ := value
    have hc := (InstanceSyntax.parse_spec input (M, bits, clock)).mp hp
    simp only [hp, Option.isSome_some, ↓reduceIte,
      InstanceSyntax.result_success input bits clock M (InputStateBound.sourceFrame input) hc] at ht
    obtain ⟨j, hj, hu⟩ := SavedWindow.run bits clock (InstanceSyntax.descriptionFrame input (InputStateBound.sourceFrame input))
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs InstanceSyntax.machine SavedWindow.machine _ _ _ i j .accept ht hu
    have hsize := instanceCode.parsed_length hc
    obtain ⟨n, M⟩ := M
    rw [instance_encode_length] at hsize
    simp only [List.length_nil] at hsize
    have hb : bits.length + clock + 2 ≤ input.length + 5 := by omega
    have hq := Nat.mul_le_mul (Nat.mul_le_mul_left 64 hb) hb
    have hj' := Nat.le_trans hj (SavedWindow.time_quadratic bits.length clock)
    have hcube := Nat.mul_le_mul_left (64 * (input.length + 5) * (input.length + 5))
      (show 1 ≤ input.length + 5 by omega)
    simp only [Nat.mul_one] at hcube
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] at hi hj' hq hcube ⊢
      omega
    · simpa only [resultTape, hp] using hv

def timePolynomial : Polynomial := [19000000, 11400000, 2280000, 152000]

theorem timePolynomial_eval (length : Nat) :
    Polynomial.eval timePolynomial length = 152000 * (length + 5) * (length + 5) * (length + 5) := by
  simp only [timePolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero,
    Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem polynomial_run (input : BitString) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (InstanceSyntax.parse input).isSome then .accept else .reject),
          resultTape input (InputStateBound.sourceFrame input)⟩ := by
  simpa only [timePolynomial_eval] using run input

theorem result_success (input bits : BitString) (clock : Nat) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : instanceCode.parse input = some ((M, bits, clock), [])) :
    resultTape input older = TapeWindow.tape bits clock
      (SavedWindow.frame bits clock (InstanceSyntax.descriptionFrame input older)) [] := by
  simp only [resultTape, (InstanceSyntax.parse_spec input (M, bits, clock)).mpr hp]

theorem parsed_run (input bits : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : instanceCode.parse input = some ((M, bits, clock), [])) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted .accept, TapeWindow.tape bits clock
          (SavedWindow.frame bits clock (InstanceSyntax.descriptionFrame input (InputStateBound.sourceFrame input))) []⟩ := by
  obtain ⟨k, hk, ht⟩ := polynomial_run input
  exact ⟨k, hk, by simpa only [(InstanceSyntax.parse_spec input (M, bits, clock)).mpr hp,
    Option.isSome_some, ↓reduceIte, result_success input bits clock M _ hp] using ht⟩

theorem result_retained_clock (input bits : BitString) (clock : Nat) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : instanceCode.parse input = some ((M, bits, clock), [])) :
    (resultTape input older).left = List.replicate (clock + 1) .blank ++ .mark ::
      (List.replicate clock .one ++ .mark :: SavedWindow.clockFrame bits (InstanceSyntax.descriptionFrame input older)) := by
  rw [result_success input bits clock M older hp]
  exact SavedWindow.retained_clock bits clock _

theorem result_preserves_older (input : BitString) (older : List Symbol) :
    ∃ before, (resultTape input older).left = before ++ .mark :: older := by
  obtain ⟨before, after, hL, hR⟩ := InstanceSyntax.result_keepsFrames input older
  cases hp : InstanceSyntax.parse input with
  | none => exact ⟨before, by simpa only [resultTape, hp] using hL⟩
  | some value =>
    obtain ⟨M, bits, clock⟩ := value
    have hc := (InstanceSyntax.parse_spec input (M, bits, clock)).mp hp
    rw [InstanceSyntax.result_success input bits clock M older hc, SavedInputReturn.output_left] at hL
    obtain ⟨added, ha⟩ := SavedWindow.preserves_older bits clock (InstanceSyntax.descriptionFrame input older)
    rw [hL] at ha
    exact ⟨added ++ before, by simpa only [resultTape, hp, List.append_assoc] using ha⟩

theorem preserves_source (input : BitString) :
    ∃ k before, k ≤ Polynomial.eval timePolynomial input.length ∧
      (steps machine (initConfig machine input) k).IsHalted ∧
      (steps machine (initConfig machine input) k).tape.left =
        before ++ .mark :: ((input.map bitToSymbol).reverse ++ [.mark]) := by
  obtain ⟨k, hk, ht⟩ := polynomial_run input
  obtain ⟨before, hb⟩ := result_preserves_older input (InputStateBound.sourceFrame input)
  refine ⟨k, before, hk, ?_, ?_⟩
  · rw [ht]; exact ⟨_, rfl⟩
  · simpa only [ht, InputStateBound.sourceFrame] using hb

theorem result_span (input bits : BitString) (clock : Nat) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : instanceCode.parse input = some ((M, bits, clock), [])) :
    tapeSpan (resultTape input older) = tapeSpan (InstanceSyntax.resultTape input older) + 2 * clock + bits.length + 2 := by
  rw [result_success input bits clock M older hp, SavedWindow.output_span,
    InstanceSyntax.result_success input bits clock M older hp, SavedInputReturn.output_span]
  omega

theorem parsed_span (input bits : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : instanceCode.parse input = some ((M, bits, clock), [])) :
    tapeSpan (resultTape input (InputStateBound.sourceFrame input)) ≤ 65 * (input.length + 5) * (input.length + 5) := by
  obtain ⟨⟨M', rest⟩, hm, _⟩ := Option.bind_eq_some_iff.mp ((InstanceSyntax.parse_spec input (M, bits, clock)).mpr hp)
  have hspan := InstanceSyntax.raw_result_span input rest M' hm
  have hs := instanceCode.parsed_length hp
  obtain ⟨n, M⟩ := M
  rw [instance_encode_length] at hs
  simp only [List.length_nil] at hs
  have hg := Nat.mul_le_mul_left (input.length + 5) (show 2 ≤ input.length + 5 by omega)
  rw [result_span input bits clock ⟨n, M⟩ _ hp]
  simp only [Nat.mul_comm (input.length + 5) 2, Nat.mul_assoc] at hg hspan ⊢
  omega

/-- The same final-span bound after a valid description, including malformed
    input/clock tails, which reject without starting window construction. -/
theorem raw_result_span (input rest : BitString) (M : Σ n, EffNTM n)
    (hp : parseMachine input = some (M, rest)) :
    tapeSpan (resultTape input (InputStateBound.sourceFrame input)) ≤ 65 * (input.length + 5) * (input.length + 5) := by
  cases hc : InstanceSyntax.parse input with
  | none =>
    have hs := InstanceSyntax.raw_result_span input rest M hp
    have hg := Nat.mul_le_mul (show 1 ≤ input.length + 5 by omega) (show 1 ≤ input.length + 5 by omega)
    simp only [resultTape, hc]
    simp only [Nat.mul_assoc] at hs ⊢
    omega
  | some value =>
    obtain ⟨M', bits, clock⟩ := value
    exact parsed_span input bits clock M' ((InstanceSyntax.parse_spec input (M', bits, clock)).mp hc)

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
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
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

/-- The replay interpreter now receives a tape constructed from raw input by
    a single TM. The variable start state is still a semantic interface. -/
theorem parsed_replay (input bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse input = some ((⟨n, M⟩, bits, clock), [])) (certificate : BitString) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      (steps machine (initConfig machine input) k).state = .halted .accept ∧
      (replayStream M ⟨.running M.start, (steps machine (initConfig machine input) k).tape⟩
        clock 0 certificate).accepts = verifyStream M bits clock certificate := by
  obtain ⟨k, hk, ht⟩ := parsed_run input bits clock ⟨n, M⟩ hp
  refine ⟨k, hk, by rw [ht], ?_⟩
  rw [ht]
  exact window_verifyStream M bits clock _ [] certificate

end PNP.Complexity.InstanceWindow
