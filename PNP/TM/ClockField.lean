import PNP.TM.BitStringField
import PNP.TM.StateBound

/-! Read the final unary clock and require the end of the instance. The
clock's ones remain on tape between marks; trailing binary data rejects. -/

namespace PNP.TM.ClockField

open PNP.Strings SegmentScan
open BitStringField (inputTape)

def endMachine : TM 1 where
  start := 0
  transition := fun _ s => ⟨.halted (if s = .blank then .accept else .reject), s, .stay⟩

def machine : TM 2 := seq StateBound.headerMachine endMachine

def check (input : BitString) : Bool :=
  match PrefixCode.parseNat input with
  | some (_, []) => true
  | _ => false

def resultTape (input : BitString) (older : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => StateBound.rejectTape input older
  | some (clock, suffix) => inputTape suffix (StateBound.sourceFrame clock older)

theorem end_exact (input : BitString) (older : List Symbol) :
    steps endMachine ⟨.running endMachine.start, inputTape input older⟩ 1 =
      ⟨.halted (if input.isEmpty then .accept else .reject), inputTape input older⟩ := by
  cases input with
  | nil => rfl
  | cons bit rest => cases bit <;> rfl

theorem run (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ input.length + 2 ∧
      steps machine ⟨.running machine.start, inputTape input older⟩ k =
        ⟨.halted (if check input then .accept else .reject), resultTape input older⟩ := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      obtain ⟨k, hk, ht⟩ := seq_bounded_reject StateBound.headerMachine endMachine _ _ (input.length + 1)
        (StateBound.header_reject input older hp)
      exact ⟨k, by omega, by simpa only [check, resultTape, hp] using ht⟩
  | some parsed =>
      obtain ⟨clock, suffix⟩ := parsed
      have hh := StateBound.header_exact clock suffix older
      rw [PrefixCode.parseNat_reconstruct input clock suffix hp] at hh
      obtain ⟨k, hk, ht⟩ := seq_bounded_runs StateBound.headerMachine endMachine _ _ _ (clock + 1) 1
        (if suffix.isEmpty then .accept else .reject) hh (end_exact suffix (StateBound.sourceFrame clock older))
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input clock suffix hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      refine ⟨k, by omega, ?_⟩
      cases suffix <;> simpa only [check, resultTape, hp, List.isEmpty_nil, List.isEmpty_cons] using ht

theorem check_iff (input : BitString) : check input = true ↔ ∃ clock, PrefixCode.parseNat input = some (clock, []) := by
  cases hp : PrefixCode.parseNat input with
  | none => simp [check, hp]
  | some parsed => obtain ⟨clock, suffix⟩ := parsed; cases suffix <;> simp [check, hp]

theorem result_keepsFrames (input : BitString) (older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (resultTape input older) := by
  cases hp : PrefixCode.parseNat input with
  | none => exact ⟨List.replicate input.length .one, [], by simp [resultTape, hp, StateBound.rejectTape, fromRight], by simp [resultTape, hp, StateBound.rejectTape, fromRight]⟩
  | some parsed =>
      obtain ⟨clock, suffix⟩ := parsed
      refine ⟨.mark :: List.replicate clock .one, suffix.map bitToSymbol, ?_, ?_⟩
      · cases suffix <;> simp [resultTape, hp, inputTape, StateBound.sourceFrame, fromRight]
      · simp only [resultTape, hp]; cases suffix <;> rfl

theorem result_span (input : BitString) (older : List Symbol) :
    tapeSpan (resultTape input older) = input.length + older.length + 2 := by
  cases hp : PrefixCode.parseNat input with
  | none => simp [resultTape, hp, StateBound.rejectTape, fromRight, tapeSpan]; omega
  | some parsed =>
      obtain ⟨clock, suffix⟩ := parsed
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input clock suffix hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      cases suffix <;> simp [resultTape, hp, inputTape, StateBound.sourceFrame, fromRight, tapeSpan] <;> simp_all <;> omega

end PNP.TM.ClockField
