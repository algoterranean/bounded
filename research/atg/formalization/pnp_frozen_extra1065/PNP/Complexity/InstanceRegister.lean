import PNP.Complexity.InstanceSyntax
import PNP.Complexity.WindowRegister
import PNP.TM.RegisteredWindow

/-!
# Raw canonical initialization of a physical head-position register

The 1016-state machine parses the complete instance, allocates the replay
clock and bounded position register, copies and pads the simulated input,
and returns at the control anchor. Its actual output represents the initial
semantic window. Malformed syntax rejects with the master source retained.
-/

namespace PNP.Complexity.InstanceRegister

open PNP.Strings PNP.TM UniversalBoundedNP

def machine : TM 1016 := seq InstanceSyntax.machine RegisteredWindow.machine

def resultTape (input : BitString) (older : List Symbol) : Tape :=
  match InstanceSyntax.parse input with
  | none => InstanceSyntax.resultTape input older
  | some (_, bits, clock) => RegisteredWindow.outputTape bits clock (InstanceSyntax.descriptionFrame input older)

def preparedMachine : TM 976 := seq InstanceSyntax.preparedMachine RegisteredWindow.machine

/-- Run with an arbitrary protected older frame and a prepared working copy. -/
theorem prepared_run (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ 152000 * (input.length + 5) * (input.length + 5) * (input.length + 5) ∧
      steps preparedMachine ⟨.running preparedMachine.start, StateBound.inputTape input older⟩ k =
        ⟨.halted (if (InstanceSyntax.parse input).isSome then .accept else .reject),
          resultTape input older⟩ := by
  obtain ⟨i, hi, ht⟩ := InstanceSyntax.prepared_run input older
  cases hp : InstanceSyntax.parse input with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject InstanceSyntax.preparedMachine RegisteredWindow.machine _ _ i ht
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.mul_assoc] at hi ⊢; omega
    · simpa only [resultTape, hp] using hu
  | some value =>
    obtain ⟨M, bits, clock⟩ := value
    have hc := (InstanceSyntax.parse_spec input (M, bits, clock)).mp hp
    simp only [hp, Option.isSome_some, ↓reduceIte,
      InstanceSyntax.result_success input bits clock M older hc] at ht
    obtain ⟨j, hj, hu⟩ := RegisteredWindow.run bits clock (InstanceSyntax.descriptionFrame input older)
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs InstanceSyntax.preparedMachine RegisteredWindow.machine _ _ _ i j .accept ht hu
    have hsize := instanceCode.parsed_length hc
    obtain ⟨n, M⟩ := M
    rw [instance_encode_length] at hsize
    simp only [List.length_nil] at hsize
    have hb : bits.length + clock + 2 ≤ input.length + 5 := by omega
    have hq := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hb) hb
    have hj' := Nat.le_trans hj (RegisteredWindow.time_quadratic bits.length clock)
    have hcube := Nat.mul_le_mul_left (128 * (input.length + 5) * (input.length + 5))
      (show 1 ≤ input.length + 5 by omega)
    simp only [Nat.mul_one] at hcube
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] at hi hj' hq hcube ⊢
      omega
    · simpa only [resultTape, hp] using hv

theorem run (input : BitString) :
    ∃ k, k ≤ 152000 * (input.length + 5) * (input.length + 5) * (input.length + 5) ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (InstanceSyntax.parse input).isSome then .accept else .reject),
          resultTape input (InputStateBound.sourceFrame input)⟩ := by
  obtain ⟨i, hi, ht⟩ := InstanceSyntax.run input
  cases hp : InstanceSyntax.parse input with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject InstanceSyntax.machine RegisteredWindow.machine _ _ i ht
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.mul_assoc] at hi ⊢; omega
    · simpa only [resultTape, hp] using hu
  | some value =>
    obtain ⟨M, bits, clock⟩ := value
    have hc := (InstanceSyntax.parse_spec input (M, bits, clock)).mp hp
    simp only [hp, Option.isSome_some, ↓reduceIte,
      InstanceSyntax.result_success input bits clock M (InputStateBound.sourceFrame input) hc] at ht
    obtain ⟨j, hj, hu⟩ := RegisteredWindow.run bits clock (InstanceSyntax.descriptionFrame input (InputStateBound.sourceFrame input))
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs InstanceSyntax.machine RegisteredWindow.machine _ _ _ i j .accept ht hu
    have hsize := instanceCode.parsed_length hc
    obtain ⟨n, M⟩ := M
    rw [instance_encode_length] at hsize
    simp only [List.length_nil] at hsize
    have hb : bits.length + clock + 2 ≤ input.length + 5 := by omega
    have hq := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hb) hb
    have hj' := Nat.le_trans hj (RegisteredWindow.time_quadratic bits.length clock)
    have hcube := Nat.mul_le_mul_left (128 * (input.length + 5) * (input.length + 5))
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
    resultTape input older = RegisteredWindow.outputTape bits clock (InstanceSyntax.descriptionFrame input older) := by
  simp only [resultTape, (InstanceSyntax.parse_spec input (M, bits, clock)).mpr hp]

theorem parsed_run (input bits : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : instanceCode.parse input = some ((M, bits, clock), [])) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted .accept, RegisteredWindow.outputTape bits clock (InstanceSyntax.descriptionFrame input (InputStateBound.sourceFrame input))⟩ := by
  obtain ⟨k, hk, ht⟩ := polynomial_run input
  exact ⟨k, hk, by simpa only [(InstanceSyntax.parse_spec input (M, bits, clock)).mpr hp,
    Option.isSome_some, ↓reduceIte, result_success input bits clock M _ hp] using ht⟩

theorem result_retained_clock (input bits : BitString) (clock : Nat) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : instanceCode.parse input = some ((M, bits, clock), [])) :
    (resultTape input older).left = List.replicate (clock + 1) .one ++ .mark ::
      (List.replicate clock .zero ++ .mark :: (List.replicate clock .one ++
        .mark :: SavedWindow.clockFrame bits (InstanceSyntax.descriptionFrame input older))) := by
  rw [result_success input bits clock M older hp]
  exact RegisteredWindow.retained_clock bits clock _

theorem result_preserves_older (input : BitString) (older : List Symbol) :
    ∃ before, (resultTape input older).left = before ++ .mark :: older := by
  obtain ⟨before, after, hL, hR⟩ := InstanceSyntax.result_keepsFrames input older
  cases hp : InstanceSyntax.parse input with
  | none => exact ⟨before, by simpa only [resultTape, hp] using hL⟩
  | some value =>
    obtain ⟨M, bits, clock⟩ := value
    have hc := (InstanceSyntax.parse_spec input (M, bits, clock)).mp hp
    rw [InstanceSyntax.result_success input bits clock M older hc, SavedInputReturn.output_left] at hL
    obtain ⟨added, ha⟩ := RegisteredWindow.preserves_older bits clock (InstanceSyntax.descriptionFrame input older)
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
    tapeSpan (resultTape input older) = tapeSpan (InstanceSyntax.resultTape input older) + 4 * clock + bits.length + 5 := by
  rw [result_success input bits clock M older hp, RegisteredWindow.output_span,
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
  have hg := Nat.mul_le_mul_left (input.length + 5) (show 5 ≤ input.length + 5 by omega)
  rw [result_span input bits clock ⟨n, M⟩ _ hp]
  simp only [Nat.mul_comm (input.length + 5) 5, Nat.mul_assoc] at hg hspan ⊢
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

def controlFrame (encoded bits : BitString) (clock : Nat) : List Symbol :=
  RegisteredWindow.frame bits clock (InstanceSyntax.descriptionFrame encoded (InputStateBound.sourceFrame encoded))

def semanticTape (encoded bits : BitString) (clock : Nat) : Tape :=
  TapeWindow.tape bits clock (controlFrame encoded bits clock) []

theorem initial_offset (encoded bits : BitString) (clock : Nat) :
    headOffset (controlFrame encoded bits clock) (semanticTape encoded bits clock) = clock + 1 := by
  have h := headOffset_of_frame (controlFrame encoded bits clock) (List.replicate (clock + 1) .blank)
    (semanticTape encoded bits clock) (by cases bits <;> rfl)
  simpa only [List.length_replicate] using h

/-- The actual initialized tape satisfies the formerly supplied representation
    hypothesis. The physical head is at the control anchor, not the simulated head. -/
theorem parsed_represents (encoded bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ k, k ≤ Polynomial.eval timePolynomial encoded.length ∧
      (steps machine (initConfig machine encoded) k).state = .halted .accept ∧
      WindowRegister.Represents (2 * clock + 1) (controlFrame encoded bits clock) (controlFrame encoded bits clock)
        (semanticTape encoded bits clock) (steps machine (initConfig machine encoded) k).tape := by
  obtain ⟨k, hk, ht⟩ := parsed_run encoded bits clock ⟨n, M⟩ hp
  refine ⟨k, hk, by rw [ht], ?_⟩
  rw [ht]
  exact WindowRegister.initial bits clock (controlFrame encoded bits clock) (controlFrame encoded bits clock) []

def readMachine : TM 1188 := seq machine (IndexedCell.machine id)

/-- Raw initialization followed by reading the actual initial simulated cell.
    The symbol is returned at the control anchor, which the caller must restore. -/
theorem parsed_read (encoded bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ k, k ≤ Polynomial.eval timePolynomial encoded.length + IndexedCell.time (clock + 1) ∧
      steps readMachine (initConfig readMachine encoded) k =
        ⟨.halted .accept, (RegisteredWindow.outputTape bits clock
          (InstanceSyntax.descriptionFrame encoded (InputStateBound.sourceFrame encoded))).write (initTape bits).head⟩ := by
  obtain ⟨i, hi, hu⟩ := parsed_run encoded bits clock ⟨n, M⟩ hp
  let F := PositionRegister.frame clock (controlFrame encoded bits clock)
  let S := semanticTape encoded bits clock
  have hdata : RegisteredWindow.windowData bits clock =
      List.replicate (clock + 1) .blank ++ S.head :: S.right := by
    have hR : S.head :: S.right = bits.map bitToSymbol ++ List.replicate (clock + 1) .blank ++ [.mark] := by
      cases bits <;> rfl
    simp only [RegisteredWindow.windowData, hR, List.append_assoc]
  obtain ⟨j, hj, hv⟩ := IndexedCell.run id (List.replicate (clock + 1) .blank) S.head F S.right
  have hhead : S.head = (initTape bits).head := by cases bits <;> rfl
  simp only [List.length_replicate, id_eq, ← hdata] at hv
  change steps (IndexedCell.machine id) ⟨.running (IndexedCell.machine id).start,
    RegisteredWindow.outputTape bits clock (InstanceSyntax.descriptionFrame encoded (InputStateBound.sourceFrame encoded))⟩ j = _ at hv
  obtain ⟨k, hk, hw⟩ := seq_bounded_runs machine (IndexedCell.machine id) _ _ _ i j .accept hu hv
  refine ⟨k, by simp only [List.length_replicate] at hj; omega, ?_⟩
  simpa only [IndexedCell.outputTape, hhead] using hw

def actionMachine (write : Symbol) (move : Direction) : TM 1089 :=
  seq machine (IndexedTapeStep.machine (fun _ => write) move)

/-- Raw input followed by an actual selected transition's tape action. The
    write/move pair is fixed in finite control; lookup, next-state storage,
    and the replay controller are still separate obligations. -/
theorem first_action (encoded bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), []))
    (hc : 0 < clock) (choice : Nat) (tr : Transition n)
    (ht : (M.choices M.start (semanticTape encoded bits clock).head)[choice]? = some tr) :
    ∃ k output, k ≤ Polynomial.eval timePolynomial encoded.length + IndexedTapeStep.time (clock + 1) ∧
      steps (actionMachine tr.write tr.move) (initConfig (actionMachine tr.write tr.move) encoded) k =
        ⟨.halted .accept, output⟩ ∧
      WindowRegister.Represents (2 * clock + 1) (controlFrame encoded bits clock) (controlFrame encoded bits clock)
        (M.choiceStep ⟨.running M.start, semanticTape encoded bits clock⟩ choice).tape output := by
  obtain ⟨i, hi, hu⟩ := parsed_run encoded bits clock ⟨n, M⟩ hp
  let physical := RegisteredWindow.outputTape bits clock
    (InstanceSyntax.descriptionFrame encoded (InputStateBound.sourceFrame encoded))
  have hrep : WindowRegister.Represents (2 * clock + 1) (controlFrame encoded bits clock) (controlFrame encoded bits clock)
      (semanticTape encoded bits clock) physical :=
    WindowRegister.initial bits clock (controlFrame encoded bits clock) (controlFrame encoded bits clock) []
  obtain ⟨j, output, hj, hv, hr⟩ := WindowRegister.selected_tape_action M bits clock
    (controlFrame encoded bits clock) (controlFrame encoded bits clock) [] [] hc physical M.start choice tr rfl ht hrep
  change j ≤ IndexedTapeStep.time (headOffset (controlFrame encoded bits clock) (semanticTape encoded bits clock)) at hj
  rw [initial_offset] at hj
  obtain ⟨k, hk, hw⟩ := seq_bounded_runs machine (IndexedTapeStep.machine (fun _ => tr.write) tr.move)
    _ _ _ i j .accept hu hv
  exact ⟨k, _, by omega, hw, hr⟩

theorem first_action_polynomial (encoded bits : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), []))
    (hc : 0 < clock) (choice : Nat) (tr : Transition n)
    (ht : (M.choices M.start (semanticTape encoded bits clock).head)[choice]? = some tr) :
    ∃ k output, k ≤ 153000 * (encoded.length + 5) * (encoded.length + 5) * (encoded.length + 5) ∧
      steps (actionMachine tr.write tr.move) (initConfig (actionMachine tr.write tr.move) encoded) k =
        ⟨.halted .accept, output⟩ ∧
      WindowRegister.Represents (2 * clock + 1) (controlFrame encoded bits clock) (controlFrame encoded bits clock)
        (M.choiceStep ⟨.running M.start, semanticTape encoded bits clock⟩ choice).tape output := by
  obtain ⟨k, output, hk, hu, hr⟩ := first_action encoded bits clock M hp hc choice tr ht
  have hs := instanceCode.parsed_length hp
  rw [instance_encode_length] at hs
  simp only [List.length_nil] at hs
  let S := encoded.length + 5
  have hi : clock + 1 ≤ S := by omega
  have hsq := Nat.mul_le_mul hi hi
  have hlin := Nat.mul_le_mul_left S (show 1 ≤ S by omega)
  have hcube := Nat.mul_le_mul_left (S * S) (show 1 ≤ S by omega)
  have hl : 24 * (clock + 1) + 17 ≤ 41 * S := by omega
  rw [timePolynomial_eval, IndexedTapeStep.time_eq] at hk
  change k ≤ 152000 * S * S * S + (10 * (clock + 1) * (clock + 1) + 24 * (clock + 1) + 17) at hk
  refine ⟨k, output, ?_, hu, hr⟩
  change k ≤ 153000 * S * S * S
  simp only [Nat.mul_one, Nat.mul_assoc] at hlin hcube hk ⊢
  omega

end PNP.Complexity.InstanceRegister
