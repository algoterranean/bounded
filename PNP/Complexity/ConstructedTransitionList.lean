import PNP.Complexity.TransitionListValidation
import PNP.TM.ValidatedList
import PNP.TM.InputStateBound

/-!
# A raw-input semantic list benchmark without supplied counters

The record is a unary state-count header followed by one counted transition
list. Bound construction, item-counter preparation, allocation, reversal,
validation, and source backup all run in one fixed machine. Acceptance agrees
with the existing parsers on every binary input, and successful runs leave the
exact following suffix. The complete canonical machine also has start-state
and enclosing row headers; this benchmark does not parse those structures.
-/

namespace PNP.Complexity.ConstructedTransitionList

open PNP.Strings PNP.TM PNP.TM.Encoding UniversalBoundedNP

theorem list_check_eq_parse (n : Nat) (input : BitString) :
    ValidatedList.check (12 * (n + 2)) input = ((transitionCode n).list.parse input).isSome := by
  cases hp : PrefixCode.parseNat input with
  | none => simp [ValidatedList.check, PrefixCode.list, hp]
  | some parsed =>
      obtain ⟨count, payload⟩ := parsed
      simp only [ValidatedList.check, hp, transition_fields_check_eq_parse]
      change _ = ((PrefixCode.parseNat input).bind (fun p => PrefixCode.parseItems (transitionCode n) p.1 p.2)).isSome
      rw [hp]
      rfl

theorem list_result_success (n : Nat) (input suffix : BitString) (values : List (Transition n))
    (leftFrame : List Symbol) (hp : (transitionCode n).list.parse input = some (values, suffix)) :
    ValidatedList.resultTape (12 * (n + 2)) input leftFrame =
      ValidatedFields.exitTape values.length (12 * (n + 2)) (PrefixCode.encodeItems (transitionCode n) values).length
        (suffix.map bitToSymbol ++ [.blank]) (CounterPrepare.copyFrame (12 * (n + 2)) values.length leftFrame) := by
  obtain ⟨payload, hh, hi, _⟩ := PrefixCode.list_parse_header (transitionCode n) hp
  have ht := ValidatedFields.resultTape_success (transitionCode n) encodeTransition (12 * (n + 2))
    (by intro tr; rfl) (by
      intro tr
      exact (decodeTransition_isSome_iff n (encodeTransition tr)).mp (by rw [encodeTransition_decode]; rfl))
    0 values.length 0 payload values suffix (CounterPrepare.copyFrame (12 * (n + 2)) values.length leftFrame) [] hi
  simpa only [ValidatedList.resultTape, hh, Nat.zero_add] using ht

def machine : TM 292 := seq StateBound.machine ValidatedList.machine

def check (input : BitString) : Bool :=
  match PrefixCode.parseNat input with
  | none => false
  | some (n, payload) => ((transitionCode n).list.parse payload).isSome

def resultTape (input : BitString) (leftFrame : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => StateBound.rejectTape input leftFrame
  | some (n, payload) => ValidatedList.resultTape (12 * (n + 2)) payload (StateBound.sourceFrame n leftFrame)

/-- Includes either missing header, truncated items, and invalid transition codes. -/
theorem run (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 890 * (input.length + 5) * (input.length + 5) ∧
      steps machine ⟨.running machine.start, StateBound.inputTape input leftFrame⟩ k =
        ⟨.halted (if check input then .accept else .reject), resultTape input leftFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := StateBound.run input leftFrame
  cases hp : PrefixCode.parseNat input with
  | none =>
      simp only [hp, StateBound.resultTape] at ht
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject StateBound.machine ValidatedList.machine _ _ i ht
      refine ⟨k, Nat.le_trans (Nat.le_trans hk hi) ?_, by simpa only [check, resultTape, hp] using hu⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 26 ≤ 890))
  | some parsed =>
      obtain ⟨n, payload⟩ := parsed
      simp only [hp, StateBound.resultTape] at ht
      obtain ⟨j, hj, hu⟩ := ValidatedList.run (12 * (n + 2)) payload (StateBound.sourceFrame n leftFrame)
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs StateBound.machine ValidatedList.machine _ _ _ i j
        (if ValidatedList.check (12 * (n + 2)) payload then .accept else .reject) ht hu
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input n payload hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      have hm := Nat.mul_le_mul
        (show 6 * (12 * (n + 2) + payload.length + 5) ≤ 72 * (input.length + 5) by omega)
        (show 12 * (n + 2) + payload.length + 5 ≤ 12 * (input.length + 5) by omega)
      have hsum := Nat.add_le_add hi (Nat.le_trans hj hm)
      refine ⟨k, Nat.le_trans hk ?_, by simpa only [check, resultTape, hp, list_check_eq_parse] using hv⟩
      have hprod : 72 * (input.length + 5) * (12 * (input.length + 5)) =
          864 * ((input.length + 5) * (input.length + 5)) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hprod] at hsum
      simp only [Nat.mul_assoc] at hsum ⊢
      omega

theorem result_keepsFrames (input : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (resultTape input leftFrame) := by
  cases hp : PrefixCode.parseNat input with
  | none => simpa only [resultTape, StateBound.resultTape, hp] using StateBound.result_keepsFrames input leftFrame
  | some parsed =>
      obtain ⟨n, payload⟩ := parsed
      obtain ⟨before, after, hl, hr⟩ := ValidatedList.result_keepsFrames (12 * (n + 2)) payload (StateBound.sourceFrame n leftFrame)
      refine ⟨before ++ .mark :: List.replicate n .one, after, ?_, ?_⟩
      · simpa only [resultTape, hp, StateBound.sourceFrame, List.append_assoc, List.cons_append] using hl
      · simpa only [resultTape, hp] using hr

def rawMachine : TM 332 := seq InputBackup.machine machine
def timePolynomial : Polynomial := [22264, 8916, 894]

/-- The entire operation begins on standard raw input, with no supplied
    anchors, scratch, state bound, or item counter. -/
theorem raw_run (input : BitString) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps rawMachine (initConfig rawMachine input) k =
        ⟨.halted (if check input then .accept else .reject), resultTape input (InputStateBound.sourceFrame input)⟩ := by
  obtain ⟨i, hi, hb⟩ := InputBackup.backup_run input
  rw [InputStateBound.backup_bound_layout] at hb
  obtain ⟨j, hj, ht⟩ := run input (InputStateBound.sourceFrame input)
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs InputBackup.machine machine (initTape input) _ _ i j
    (if check input then .accept else .reject) hb ht
  refine ⟨k, Nat.le_trans hk ?_, hu⟩
  have hsum := Nat.add_le_add hi hj
  have hpoly : Polynomial.eval InputBackup.timePolynomial input.length +
      890 * (input.length + 5) * (input.length + 5) = Polynomial.eval timePolynomial input.length := by
    simp only [InputBackup.timePolynomial, timePolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul,
      Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc]
    have hsq : 890 * input.length * input.length = input.length * input.length * 890 := by
      rw [Nat.mul_comm 890 input.length, Nat.mul_assoc, Nat.mul_comm 890 input.length, ← Nat.mul_assoc]
    rw [hsq]
    omega
  rwa [hpoly] at hsum

theorem raw_preserves_source (input : BitString) :
    ∃ k before, k ≤ Polynomial.eval timePolynomial input.length ∧
      (steps rawMachine (initConfig rawMachine input) k).IsHalted ∧
      (steps rawMachine (initConfig rawMachine input) k).tape.left =
        before ++ .mark :: ((input.map bitToSymbol).reverse ++ [.mark]) := by
  obtain ⟨k, hk, ht⟩ := raw_run input
  obtain ⟨before, _, hf, _⟩ := result_keepsFrames input (InputStateBound.sourceFrame input)
  refine ⟨k, before, hk, ?_, ?_⟩
  · rw [ht]
    exact ⟨_, rfl⟩
  · simpa only [ht, InputStateBound.sourceFrame] using hf

theorem parsed_raw_run (input payload suffix : BitString) (n : Nat) (values : List (Transition n))
    (hh : PrefixCode.parseNat input = some (n, payload))
    (hl : (transitionCode n).list.parse payload = some (values, suffix)) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps rawMachine (initConfig rawMachine input) k =
        ⟨.halted .accept, ValidatedFields.exitTape values.length (12 * (n + 2))
          (PrefixCode.encodeItems (transitionCode n) values).length (suffix.map bitToSymbol ++ [.blank])
          (CounterPrepare.copyFrame (12 * (n + 2)) values.length
            (StateBound.sourceFrame n (InputStateBound.sourceFrame input)))⟩ := by
  obtain ⟨k, hk, ht⟩ := raw_run input
  exact ⟨k, hk, by simpa only [check, resultTape, hh, hl, Option.isSome_some, ↓reduceIte,
    list_result_success n payload suffix values _ hl] using ht⟩

theorem raw_accepts_iff (input : BitString) :
    (∃ k, (steps rawMachine (initConfig rawMachine input) k).state = .halted .accept) ↔ check input = true := by
  obtain ⟨k, _, ht⟩ := raw_run input
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : check input = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

end PNP.Complexity.ConstructedTransitionList
