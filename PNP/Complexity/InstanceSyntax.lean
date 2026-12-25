import PNP.Complexity.MachineDescriptionCheck
import PNP.Complexity.InstanceTail

/-! A raw-input canonical instance parser. The machine validates syntax and
prepares a copy of the simulated input with a retained clock. It does not
decide whether the described nondeterministic machine accepts. -/

namespace PNP.Complexity.InstanceSyntax

open PNP.Strings PNP.TM UniversalBoundedNP

def machine : TM 833 := seq MachineDescriptionCheck.rawMachine InstanceTail.machine

def parse (input : BitString) : Option Instance := do
  let (M, rest) ← parseMachine input
  let (bits, clock) ← InstanceTail.parse rest
  pure (M, bits, clock)

theorem parse_spec (input : BitString) (value : Instance) :
    parse input = some value ↔ instanceCode.parse input = some (value, []) := by
  constructor
  · intro hp
    obtain ⟨⟨M, rest⟩, hm, ht⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨⟨bits, clock⟩, hc, heq⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj heq
    have hc' := (InstanceTail.parse_spec rest bits clock).mp hc
    change (parseMachine input).bind (fun p => ((PrefixCode.bits.prod PrefixCode.nat).parse p.2).bind
      (fun q => some ((p.1, q.1), q.2))) = _
    rw [hm]
    change ((PrefixCode.bits.prod PrefixCode.nat).parse rest).bind (fun q => some ((M, q.1), q.2)) = _
    rw [hc']; rfl
  · intro hp
    obtain ⟨⟨M, rest⟩, hm, ht⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨⟨⟨bits, clock⟩, suffix⟩, hc, heq⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj heq
    have hc' := (InstanceTail.parse_spec rest bits clock).mpr hc
    change parseMachine input = some (M, rest) at hm
    simp [parse, hm, hc']

def descriptionFrame (input : BitString) (older : List Symbol) : List Symbol :=
  (MachineDescriptionCheck.resultTape input older).left.tail

private theorem rows_entry (n used gap : Nat) (rows : List (Row n)) (suffix : BitString) (word older : List Symbol) :
    ∃ frame, TransitionRows.parsedTape n used gap rows suffix word older = BitStringField.inputTape suffix frame := by
  induction rows generalizing used gap word with
  | nil =>
      exact ⟨List.replicate gap .blank ++ List.replicate (12 * (n + 2)) .one ++
        .mark :: TransitionRowNavigation.protectedFrame word (OuterCounter.frame used 0 older), rfl⟩
  | cons row rows ih => exact ih (used + 1) (TransitionRows.nextGap n gap row) (TransitionRows.nextWord n gap row word)

theorem description_entry (input suffix : BitString) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : parseMachine input = some (M, suffix)) :
    MachineDescriptionCheck.resultTape input older = BitStringField.inputTape suffix (descriptionFrame input older) := by
  obtain ⟨n, start, rest, table, body, rows, hn, hs, hstart, hc, hr⟩ := MachineDescriptionCheck.parse_headers input suffix M hp
  obtain ⟨frame, hf⟩ := rows_entry n 0 (start + n + 2) rows suffix [] older
  have he : MachineDescriptionCheck.resultTape input older = BitStringField.inputTape suffix frame := by
    rw [MachineDescriptionCheck.result_after_headers n start input rest table body older hn hs hstart hc,
      TransitionRows.result_success n 0 n (start + n + 2) body suffix rows [] older hr, hf]
  have hframe : descriptionFrame input older = frame := by
    rw [descriptionFrame, he]; cases suffix <;> rfl
  simpa only [hframe] using he

def resultTape (input : BitString) (older : List Symbol) : Tape :=
  match parseMachine input with
  | none => MachineDescriptionCheck.resultTape input older
  | some (_, rest) => InstanceTail.resultTape rest (descriptionFrame input older)

def preparedMachine : TM 793 := seq MachineDescriptionCheck.machine InstanceTail.machine

/-- Run with an arbitrary protected older frame and a prepared working copy. -/
theorem prepared_run (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ 151000 * (input.length + 5) * (input.length + 5) * (input.length + 5) ∧
      steps preparedMachine ⟨.running preparedMachine.start, StateBound.inputTape input older⟩ k =
        ⟨.halted (if (parse input).isSome then .accept else .reject), resultTape input older⟩ := by
  obtain ⟨i, hi, ht⟩ := MachineDescriptionCheck.run input older
  rw [MachineDescriptionCheck.check_eq_parse] at ht
  cases hp : parseMachine input with
  | none =>
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject MachineDescriptionCheck.machine InstanceTail.machine _ _ i ht
      refine ⟨k, ?_, ?_⟩
      · simp only [Nat.mul_assoc] at hi ⊢; omega
      · simpa only [parse, resultTape, hp] using hu
  | some parsed =>
      obtain ⟨M, rest⟩ := parsed
      simp only [hp, Option.isSome_some, ↓reduceIte,
        description_entry input rest M older hp] at ht
      obtain ⟨j, hj, hu⟩ := InstanceTail.run rest (descriptionFrame input older)
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs MachineDescriptionCheck.machine InstanceTail.machine _ _ _ i j
        (if (InstanceTail.parse rest).isSome then .accept else .reject) ht hu
      have hlen := PrefixCode.parsed_length machineCode hp
      have hs : rest.length + 5 ≤ input.length + 5 := by omega
      have hq := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs) hs
      have hcube := Nat.mul_le_mul_left (3 * (input.length + 5) * (input.length + 5))
        (show 1 ≤ input.length + 5 by omega)
      simp only [Nat.mul_one] at hcube
      refine ⟨k, ?_, ?_⟩
      · simp only [Nat.mul_assoc] at hi hj hq hcube ⊢; omega
      · cases hc : InstanceTail.parse rest <;> simpa [parse, resultTape, hp, hc] using hv

theorem run (input : BitString) :
    ∃ k, k ≤ 151000 * (input.length + 5) * (input.length + 5) * (input.length + 5) ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (parse input).isSome then .accept else .reject), resultTape input (InputStateBound.sourceFrame input)⟩ := by
  obtain ⟨i, hi, ht⟩ := MachineDescriptionCheck.raw_run input
  cases hp : parseMachine input with
  | none =>
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject MachineDescriptionCheck.rawMachine InstanceTail.machine _ _ i ht
      refine ⟨k, ?_, ?_⟩
      · simp only [Nat.mul_assoc] at hi ⊢; omega
      · simpa only [parse, resultTape, hp] using hu
  | some parsed =>
      obtain ⟨M, rest⟩ := parsed
      simp only [hp, Option.isSome_some, ↓reduceIte,
        description_entry input rest M (InputStateBound.sourceFrame input) hp] at ht
      obtain ⟨j, hj, hu⟩ := InstanceTail.run rest (descriptionFrame input (InputStateBound.sourceFrame input))
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs MachineDescriptionCheck.rawMachine InstanceTail.machine _ _ _ i j
        (if (InstanceTail.parse rest).isSome then .accept else .reject) ht hu
      have hlen := PrefixCode.parsed_length machineCode hp
      have hs : rest.length + 5 ≤ input.length + 5 := by omega
      have hq := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs) hs
      have hcube := Nat.mul_le_mul_left (3 * (input.length + 5) * (input.length + 5))
        (show 1 ≤ input.length + 5 by omega)
      simp only [Nat.mul_one] at hcube
      refine ⟨k, ?_, ?_⟩
      · simp only [Nat.mul_assoc] at hi hj hq hcube ⊢; omega
      · cases hc : InstanceTail.parse rest <;> simpa [parse, resultTape, hp, hc] using hv

def timePolynomial : Polynomial := [18875000, 11325000, 2265000, 151000]

theorem timePolynomial_eval (length : Nat) :
    Polynomial.eval timePolynomial length = 151000 * (length + 5) * (length + 5) * (length + 5) := by
  simp only [timePolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero,
    Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem polynomial_run (input : BitString) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted (if (parse input).isSome then .accept else .reject), resultTape input (InputStateBound.sourceFrame input)⟩ := by
  simpa only [timePolynomial_eval] using run input

theorem result_keepsFrames (input : BitString) (older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (resultTape input older) := by
  cases hp : parseMachine input with
  | none => simpa only [resultTape, hp] using MachineDescriptionCheck.result_keepsFrames input older
  | some parsed =>
      obtain ⟨M, rest⟩ := parsed
      obtain ⟨before, _, hl, _⟩ := MachineDescriptionCheck.result_keepsFrames input older
      rw [description_entry input rest M older hp] at hl
      have he : (BitStringField.inputTape rest (descriptionFrame input older)).left = .mark :: descriptionFrame input older := by
        cases rest <;> rfl
      rw [he] at hl
      obtain ⟨added, after, hl', hr'⟩ := InstanceTail.result_keepsFrames rest (descriptionFrame input older)
      rw [hl] at hl'
      refine ⟨added ++ before, after, ?_, ?_⟩
      · simpa only [resultTape, hp, List.append_assoc] using hl'
      · simpa only [resultTape, hp] using hr'

theorem preserves_source (input : BitString) :
    ∃ k before, k ≤ Polynomial.eval timePolynomial input.length ∧
      (steps machine (initConfig machine input) k).IsHalted ∧
      (steps machine (initConfig machine input) k).tape.left =
        before ++ .mark :: ((input.map bitToSymbol).reverse ++ [.mark]) := by
  obtain ⟨k, hk, ht⟩ := polynomial_run input
  obtain ⟨before, _, hf, _⟩ := result_keepsFrames input (InputStateBound.sourceFrame input)
  refine ⟨k, before, hk, ?_, ?_⟩
  · rw [ht]; exact ⟨_, rfl⟩
  · simpa only [ht, InputStateBound.sourceFrame] using hf

theorem result_success (input bits : BitString) (clock : Nat) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : instanceCode.parse input = some ((M, bits, clock), [])) :
    resultTape input older = SavedInputReturn.outputTape bits clock (descriptionFrame input older) := by
  obtain ⟨⟨M', rest⟩, hm, ht⟩ := Option.bind_eq_some_iff.mp ((parse_spec input (M, bits, clock)).mpr hp)
  obtain ⟨⟨bits', clock'⟩, hc, heq⟩ := Option.bind_eq_some_iff.mp ht
  cases Option.some.inj heq
  simp only [resultTape, hm, InstanceTail.result_success rest bits clock (descriptionFrame input older) hc]

theorem parsed_run (input bits : BitString) (clock : Nat) (M : Σ n, EffNTM n)
    (hp : instanceCode.parse input = some ((M, bits, clock), [])) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine (initConfig machine input) k =
        ⟨.halted .accept, SavedInputReturn.outputTape bits clock (descriptionFrame input (InputStateBound.sourceFrame input))⟩ ∧
      readOutput (steps machine (initConfig machine input) k).tape = some bits := by
  obtain ⟨k, hk, ht⟩ := polynomial_run input
  have he : steps machine (initConfig machine input) k =
      ⟨.halted .accept, SavedInputReturn.outputTape bits clock (descriptionFrame input (InputStateBound.sourceFrame input))⟩ := by
    simpa only [(parse_spec input (M, bits, clock)).mpr hp, Option.isSome_some, ↓reduceIte,
      result_success input bits clock M (InputStateBound.sourceFrame input) hp] using ht
  exact ⟨k, hk, he, by rw [he]; exact SavedInputReturn.output bits clock _⟩

theorem accepts_iff (input : BitString) :
    (∃ k, (steps machine (initConfig machine input) k).state = .halted .accept) ↔
      ∃ value, instanceCode.parse input = some (value, []) := by
  obtain ⟨k, _, ht⟩ := polynomial_run input
  have hspec : (parse input).isSome = true ↔ ∃ value, instanceCode.parse input = some (value, []) := by
    rw [Option.isSome_iff_exists]
    exact exists_congr (fun value => parse_spec input value)
  rw [← hspec]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : (parse input).isSome = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

theorem result_span (input rest : BitString) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : parseMachine input = some (M, rest)) :
    tapeSpan (resultTape input older) = tapeSpan (MachineDescriptionCheck.resultTape input older) + 1 := by
  rw [resultTape, hp]
  simp only [InstanceTail.result_span]
  rw [description_entry input rest M older hp]
  cases rest <;> simp [BitStringField.inputTape, SegmentScan.fromRight, tapeSpan] <;> omega

theorem raw_result_span (input rest : BitString) (M : Σ n, EffNTM n)
    (hp : parseMachine input = some (M, rest)) :
    tapeSpan (resultTape input (InputStateBound.sourceFrame input)) ≤ 64 * (input.length + 5) * (input.length + 5) + 1 := by
  rw [result_span input rest M _ hp]
  exact Nat.add_le_add_right (MachineDescriptionCheck.raw_result_span input rest M hp) 1

theorem polynomial_time : polyTime machine := by
  refine ⟨timePolynomial, ?_⟩
  intro input
  obtain ⟨k, hk, ht⟩ := polynomial_run input
  have hh : (steps machine (initConfig machine input) k).IsHalted := by rw [ht]; exact ⟨_, rfl⟩
  change (steps machine (initConfig machine input) (Polynomial.eval timePolynomial input.length)).IsHalted
  rw [show Polynomial.eval timePolynomial input.length = k + (Polynomial.eval timePolynomial input.length - k) by omega,
    steps_add, steps_of_halted hh]
  exact hh

/-- Membership here means well-formed syntax, independently of NTM acceptance. -/
def wellFormed : PNP.Problems.Language := fun input => ∃ value, instanceCode.parse input = some (value, [])

theorem wellFormed_inP : inP wellFormed :=
  ⟨833, machine, fun input => ⟨polyTime_halts polynomial_time input, accepts_iff input⟩, polynomial_time⟩

end PNP.Complexity.InstanceSyntax
