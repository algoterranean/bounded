import PNP.TM.CounterPrepare

/-! Read an actual list header, construct its item-counter layout, and validate
the declared fields against the supplied bound. Allocation and every head
movement are included in this 58-state machine's quadratic bound. -/

namespace PNP.TM.ValidatedList

open PNP.Strings

def machine : TM 58 := seq CounterPrepare.machine ValidatedFields.machine

def check (bound : Nat) (input : BitString) : Bool :=
  match PrefixCode.parseNat input with
  | none => false
  | some (count, suffix) => ValidatedFields.check bound count suffix

def resultTape (bound : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => CounterPrepare.rejectTape bound input leftFrame
  | some (count, suffix) => ValidatedFields.resultTape 0 count bound 0 suffix
      (CounterPrepare.copyFrame bound count leftFrame) []

theorem run (bound : Nat) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 6 * (bound + input.length + 5) * (bound + input.length + 5) ∧
      steps machine ⟨.running machine.start, CounterPrepare.inputTape bound input leftFrame⟩ k =
        ⟨.halted (if check bound input then .accept else .reject), resultTape bound input leftFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := CounterPrepare.run bound input leftFrame
  cases hp : PrefixCode.parseNat input with
  | none =>
      simp only [hp, CounterPrepare.resultTape] at ht
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject CounterPrepare.machine ValidatedFields.machine _ _ i ht
      refine ⟨k, Nat.le_trans (Nat.le_trans hk hi) ?_, by simpa only [check, resultTape, hp] using hu⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 6))
  | some parsed =>
      obtain ⟨count, payload⟩ := parsed
      simp only [hp, CounterPrepare.resultTape] at ht
      obtain ⟨j, hj, hu⟩ := ValidatedFields.traverse_quadratic count bound 0 payload
        (CounterPrepare.copyFrame bound count leftFrame) []
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs CounterPrepare.machine ValidatedFields.machine _ _ _ i j
        (if ValidatedFields.check bound count payload then .accept else .reject) ht hu
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count payload hp)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      have hm := Nat.mul_le_mul (show 2 * (count + bound + 0 + payload.length + 4) ≤ 2 * (bound + input.length + 5) by omega)
        (show count + bound + 0 + payload.length + 4 ≤ bound + input.length + 5 by omega)
      have hsum := Nat.add_le_add hi (Nat.le_trans hj hm)
      refine ⟨k, Nat.le_trans hk ?_, by simpa only [check, resultTape, hp] using hv⟩
      simp only [Nat.mul_assoc] at hsum ⊢
      omega

theorem result_keepsFrames (bound : Nat) (input : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (resultTape bound input leftFrame) := by
  cases hp : PrefixCode.parseNat input with
  | none =>
      simpa only [resultTape, CounterPrepare.resultTape, hp] using CounterPrepare.result_keepsFrames bound input leftFrame
  | some parsed =>
      obtain ⟨count, payload⟩ := parsed
      simpa only [resultTape, hp] using CounterPrepare.keepsFrames_outer bound count leftFrame _
        (ValidatedFields.resultTape_keepsFrames 0 count bound 0 payload (CounterPrepare.copyFrame bound count leftFrame) [])

theorem accepts_iff (bound : Nat) (input : BitString) (leftFrame : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start, CounterPrepare.inputTape bound input leftFrame⟩ k).state = .halted .accept) ↔
      check bound input = true := by
  obtain ⟨k, _, ht⟩ := run bound input leftFrame
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : check bound input = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

end PNP.TM.ValidatedList
