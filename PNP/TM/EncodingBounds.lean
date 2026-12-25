import PNP.TM.Encoding

/-! Exact validity bounds for the existing numeric transition encoding. -/

namespace PNP.TM.Encoding

theorem decodeDir_isSome_iff (code : Nat) : (decodeDir code).isSome = true ↔ code < 3 := by
  cases code with
  | zero => decide
  | succ code =>
      cases code with
      | zero => decide
      | succ code => cases code <;> simp [decodeDir]

theorem decodeSymbol_isSome_iff (code : Nat) : (decodeSymbol code).isSome = true ↔ code < 4 := by
  cases code with
  | zero => decide
  | succ code =>
      cases code with
      | zero => decide
      | succ code =>
          cases code with
          | zero => decide
          | succ code => cases code <;> simp [decodeSymbol]

theorem decodeMachineState_isSome_iff (n code : Nat) :
    (decodeMachineState n code).isSome = true ↔ code < n + 2 := by
  by_cases hlt : code < n
  · simp [decodeMachineState, hlt]
    omega
  · by_cases heq : code = n
    · subst code
      simp [decodeMachineState]
    · by_cases hs : code = n + 1
      · subst code
        simp [decodeMachineState, hlt]
      · simp [decodeMachineState, hlt, heq, hs]
        omega

/-- Running states and both halt outcomes give exactly `n + 2` state codes;
    each has twelve write/move combinations. -/
theorem decodeTransition_isSome_iff (n code : Nat) :
    (decodeTransition n code).isSome = true ↔ code < 12 * (n + 2) := by
  have hd := (decodeDir_isSome_iff (code % 3)).mpr (Nat.mod_lt _ (by decide))
  have hs := (decodeSymbol_isSome_iff ((code / 3) % 4)).mpr (Nat.mod_lt _ (by decide))
  obtain ⟨dir, hdir⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨symbol, hsymbol⟩ := Option.isSome_iff_exists.mp hs
  have heq : (decodeTransition n code).isSome = (decodeMachineState n (code / 12)).isSome := by
    simp only [decodeTransition, hdir, hsymbol]
    cases decodeMachineState n (code / 12) <;> rfl
  rw [heq, decodeMachineState_isSome_iff]
  omega

end PNP.TM.Encoding
