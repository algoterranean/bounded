import PNP.TM.SavedInputReturn

/-! Validate the input/clock tail of a bounded-acceptance instance. Success
positions the copied simulated input under the head and retains its clock. -/

namespace PNP.Complexity.InstanceTail

open PNP.Strings PNP.TM
open BitStringField (inputTape nextFrame)

def finishMachine : TM 7 := seq ClockField.machine SavedInputReturn.machine
def machine : TM 24 := seq BitStringField.machine finishMachine

def parse (input : BitString) : Option (BitString × Nat) :=
  match PrefixCode.bits.parse input with
  | none => none
  | some (bits, rest) => match PrefixCode.parseNat rest with
      | some (clock, []) => some (bits, clock)
      | _ => none

theorem parse_iff (input bits : BitString) (clock : Nat) :
    parse input = some (bits, clock) ↔ ∃ rest,
      PrefixCode.bits.parse input = some (bits, rest) ∧ PrefixCode.parseNat rest = some (clock, []) := by
  cases hb : PrefixCode.bits.parse input with
  | none => simp [parse, hb]
  | some parsed =>
      obtain ⟨saved, rest⟩ := parsed
      cases hc : PrefixCode.parseNat rest with
      | none => simp [parse, hb, hc]
      | some parsed =>
          obtain ⟨time, suffix⟩ := parsed
          cases suffix <;> simp [parse, hb, hc, and_comm]
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨rest, ⟨rfl, rfl⟩, hc⟩
          · rintro ⟨_, ⟨hbits, rfl⟩, hclock⟩; simp_all

theorem parse_spec (input bits : BitString) (clock : Nat) :
    parse input = some (bits, clock) ↔ (PrefixCode.bits.prod PrefixCode.nat).parse input = some ((bits, clock), []) := by
  cases hb : PrefixCode.bits.parse input with
  | none => simp [parse, PrefixCode.prod, hb]
  | some parsed =>
      obtain ⟨saved, rest⟩ := parsed
      cases hc : PrefixCode.parseNat rest with
      | none => simp [parse, PrefixCode.prod, PrefixCode.nat, hb, hc]
      | some parsed => obtain ⟨time, suffix⟩ := parsed; cases suffix <;> simp [parse, PrefixCode.prod, PrefixCode.nat, hb, hc]

def resultTape (input : BitString) (older : List Symbol) : Tape :=
  match PrefixCode.bits.parse input with
  | none => BitStringField.resultTape input older
  | some (bits, rest) => match PrefixCode.parseNat rest with
      | some (clock, []) => SavedInputReturn.outputTape bits clock older
      | _ => ClockField.resultTape rest (nextFrame bits older)

theorem result_success (input bits : BitString) (clock : Nat) (older : List Symbol)
    (hp : parse input = some (bits, clock)) :
    resultTape input older = SavedInputReturn.outputTape bits clock older := by
  obtain ⟨rest, hb, hc⟩ := (parse_iff input bits clock).mp hp
  simp only [resultTape, hb, hc]

private theorem budget (length i j k : Nat)
    (hi : i ≤ Polynomial.eval BitStringField.timePolynomial length)
    (hj : j ≤ length + 2) (hk : k ≤ length + 3) :
    i + j + k ≤ 3 * (length + 5) * (length + 5) := by
  rw [BitStringField.timePolynomial_eval] at hi
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hi ⊢
  omega

theorem run (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ 3 * (input.length + 5) * (input.length + 5) ∧
      steps machine ⟨.running machine.start, inputTape input older⟩ k =
        ⟨.halted (if (parse input).isSome then .accept else .reject), resultTape input older⟩ := by
  obtain ⟨i, hi, ht⟩ := BitStringField.run input older
  cases hb : PrefixCode.bits.parse input with
  | none =>
      simp only [hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject BitStringField.machine finishMachine _ _ i ht
      exact ⟨k, by have h := budget input.length i 0 0 hi (by omega) (by omega); omega,
        by simpa only [parse, resultTape, hb] using hu⟩
  | some parsed =>
      obtain ⟨bits, rest⟩ := parsed
      simp only [hb, Option.isSome_some, ↓reduceIte, BitStringField.result_success input bits rest older hb] at ht
      obtain ⟨j, hj, hu⟩ := ClockField.run rest (nextFrame bits older)
      have hlen := PrefixCode.parsed_length PrefixCode.bits hb
      rw [PrefixCode.bits_encode_length] at hlen
      by_cases hc : ClockField.check rest = true
      · obtain ⟨clock, hp⟩ := (ClockField.check_iff rest).mp hc
        have hclock := congrArg List.length (PrefixCode.parseNat_reconstruct rest clock [] hp)
        simp only [List.length_append, PrefixCode.encodeNat_length, List.length_nil, Nat.add_zero] at hclock
        simp only [hc, ↓reduceIte, ClockField.resultTape, hp] at hu
        obtain ⟨a, ha, hv⟩ := seq_bounded_runs ClockField.machine SavedInputReturn.machine _ _ _ j
          (2 * bits.length + clock + 5) .accept hu (SavedInputReturn.return_exact bits clock older)
        obtain ⟨k, hk, hz⟩ := seq_bounded_runs BitStringField.machine finishMachine _ _ _ i a .accept ht hv
        have hcst := budget input.length i j (2 * bits.length + clock + 5) hi (by omega) (by omega)
        exact ⟨k, by omega, by simpa only [parse, resultTape, hb, hp] using hz⟩
      · simp only [hc] at hu
        obtain ⟨a, ha, hv⟩ := seq_bounded_reject ClockField.machine SavedInputReturn.machine _ _ j hu
        obtain ⟨k, hk, hz⟩ := seq_bounded_runs BitStringField.machine finishMachine _ _ _ i a .reject ht hv
        have hcst := budget input.length i j 0 hi (by omega) (by omega)
        refine ⟨k, by omega, ?_⟩
        cases hp : PrefixCode.parseNat rest with
        | none => simpa only [parse, resultTape, hb, hp] using hz
        | some parsed =>
            obtain ⟨clock, suffix⟩ := parsed
            cases suffix with
            | nil => simp [ClockField.check, hp] at hc
            | cons bit suffix => simpa only [parse, resultTape, hb, hp] using hz

theorem parsed_run (input bits : BitString) (clock : Nat) (older : List Symbol)
    (hp : parse input = some (bits, clock)) :
    ∃ k, k ≤ 3 * (input.length + 5) * (input.length + 5) ∧
      steps machine ⟨.running machine.start, inputTape input older⟩ k =
        ⟨.halted .accept, SavedInputReturn.outputTape bits clock older⟩ := by
  obtain ⟨k, hk, ht⟩ := run input older
  exact ⟨k, hk, by simpa only [hp, Option.isSome_some, ↓reduceIte, result_success input bits clock older hp] using ht⟩

theorem result_keepsFrames (input : BitString) (older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (resultTape input older) := by
  cases hb : PrefixCode.bits.parse input with
  | none => simpa only [resultTape, hb] using BitStringField.result_keepsFrames input older
  | some parsed =>
      obtain ⟨bits, rest⟩ := parsed
      have hkeep : UnaryLookup.KeepsFrames older [] (ClockField.resultTape rest (nextFrame bits older)) := by
        obtain ⟨before, after, hl, hr⟩ := ClockField.result_keepsFrames rest (nextFrame bits older)
        refine ⟨before ++ .mark :: (List.replicate bits.length .blank ++ .mark :: (bits.map bitToSymbol).reverse), after, ?_, hr⟩
        simpa [nextFrame, List.append_assoc] using hl
      cases hc : PrefixCode.parseNat rest with
      | none => simpa only [resultTape, hb, hc] using hkeep
      | some parsed =>
          obtain ⟨clock, suffix⟩ := parsed
          cases suffix with
          | nil => simpa only [resultTape, hb, hc] using SavedInputReturn.output_keepsFrames bits clock older
          | cons bit suffix => simpa only [resultTape, hb, hc] using hkeep

theorem result_span (input : BitString) (older : List Symbol) :
    tapeSpan (resultTape input older) = input.length + older.length + 3 := by
  cases hb : PrefixCode.bits.parse input with
  | none => simpa only [resultTape, hb] using BitStringField.result_span input older
  | some parsed =>
      obtain ⟨bits, rest⟩ := parsed
      have hlen := PrefixCode.parsed_length PrefixCode.bits hb
      rw [PrefixCode.bits_encode_length] at hlen
      have hframe : (nextFrame bits older).length = 2 * bits.length + older.length + 2 := by simp [nextFrame]; omega
      cases hc : PrefixCode.parseNat rest with
      | none => simp only [resultTape, hb, hc, ClockField.result_span, hframe]; omega
      | some parsed =>
          obtain ⟨clock, suffix⟩ := parsed
          cases suffix with
          | nil =>
              have hclock := congrArg List.length (PrefixCode.parseNat_reconstruct rest clock [] hc)
              simp only [List.length_append, PrefixCode.encodeNat_length, List.length_nil, Nat.add_zero] at hclock
              simp only [resultTape, hb, hc, SavedInputReturn.output_span]; omega
          | cons bit suffix => simp only [resultTape, hb, hc, ClockField.result_span, hframe]; omega

end PNP.Complexity.InstanceTail
