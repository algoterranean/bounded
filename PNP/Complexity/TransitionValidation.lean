import PNP.Complexity.UniversalBoundedNP
import PNP.TM.EncodingBounds
import PNP.TM.BoundedUnary

/-!
# An actual reusable on-tape transition-code check

The decoder's precise bound is `12 * (n + 2)`. The same five-state machine
works for every state count; the bound is data on tape. Acceptance matches
the existing transition parser on every binary input. Successful checks
restore the bound and advance past the complete unary code.

`TransitionListValidation` supplies the controller that combines this check
with the list-length counter. Constructing the bound from the description's
state-count header and applying the decoded transition remain separate
tape-layout and execution obligations.
-/

namespace PNP.Complexity.UniversalBoundedNP

open PNP.Strings PNP.TM PNP.TM.Encoding

theorem transition_check_eq_parse (n : Nat) (input : BitString) :
    BoundedUnary.check (12 * (n + 2)) input = ((transitionCode n).parse input).isSome := by
  rw [BoundedUnary.check_eq_parse]
  cases h : PrefixCode.parseNat input with
  | none => simp [transitionCode, h]
  | some parsed =>
      obtain ⟨value, suffix⟩ := parsed
      have hbound := decodeTransition_isSome_iff n value
      cases hd : decodeTransition n value with
      | none =>
          have hnot : ¬ value < 12 * (n + 2) := by simpa [hd] using hbound.symm
          simp [transitionCode, h, hd, hnot]
      | some tr =>
          have hlt : value < 12 * (n + 2) := hbound.mp (by simp [hd])
          simp [transitionCode, h, hd, hlt]

/-- Includes malformed unary fields and numeric codes outside the state range. -/
theorem transition_check_run (n gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * (12 * (n + 2) + gap + input.length + 3) * (12 * (n + 2) + gap + input.length + 3) ∧
      steps BoundedUnary.machine ⟨.running BoundedUnary.machine.start,
        BoundedUnary.layout 0 (12 * (n + 2)) gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if ((transitionCode n).parse input).isSome then .accept else .reject),
          BoundedUnary.resultTape 0 (12 * (n + 2)) gap input leftFrame rightFrame⟩ := by
  simpa only [transition_check_eq_parse] using
    BoundedUnary.check_quadratic (12 * (n + 2)) gap input leftFrame rightFrame

theorem transition_check_accepts_iff (n gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) :
    (∃ k, (steps BoundedUnary.machine ⟨.running BoundedUnary.machine.start,
      BoundedUnary.layout 0 (12 * (n + 2)) gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k).state =
        .halted .accept) ↔ ((transitionCode n).parse input).isSome = true := by
  rw [BoundedUnary.accepts_iff, transition_check_eq_parse]

/-- A decoded transition passes the check. The restored bound and exact
    remaining input are ready for another call. -/
theorem parsed_transition_check (n gap : Nat) (input suffix : BitString) (tr : Transition n)
    (leftFrame rightFrame : List Symbol) (hparse : (transitionCode n).parse input = some (tr, suffix)) :
    ∃ k, k ≤ 2 * (12 * (n + 2) + gap + input.length + 3) * (12 * (n + 2) + gap + input.length + 3) ∧
      steps BoundedUnary.machine ⟨.running BoundedUnary.machine.start,
        BoundedUnary.layout 0 (12 * (n + 2)) gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted .accept, BoundedUnary.layout 0 (12 * (n + 2)) (gap + encodeTransition tr + 1)
          (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ := by
  have hcode := (transitionCode n).reconstruct input tr suffix hparse
  have hh : PrefixCode.parseNat input = some (encodeTransition tr, suffix) := by
    rw [← hcode]
    exact PrefixCode.parseNat_encodeNat _ _
  have hlt := (decodeTransition_isSome_iff n (encodeTransition tr)).mp
    (by rw [encodeTransition_decode]; rfl)
  exact BoundedUnary.parsed_run (12 * (n + 2)) gap (encodeTransition tr) input suffix leftFrame rightFrame hh hlt

end PNP.Complexity.UniversalBoundedNP
