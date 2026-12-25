import PNP.Complexity.TransitionValidation
import PNP.TM.ValidatedFields

/-!
# Counted semantic transition validation on the actual tape

The same eleven-state machine works for every state count and list length.
Its two prepared unary counters hold the number of required items and the
strict transition-code bound `12 * (n + 2)`. On every binary payload, acceptance
agrees with `parseItems (transitionCode n) count`, including numeric invalidity
and missing fields. The exact suffix and retained bound are specified on
success. This does not yet construct either counter from the raw description.
-/

namespace PNP.Complexity.UniversalBoundedNP

open PNP.Strings PNP.TM PNP.TM.Encoding

theorem transition_fields_check_eq_parse (n count : Nat) (input : BitString) :
    ValidatedFields.check (12 * (n + 2)) count input =
      (PrefixCode.parseItems (transitionCode n) count input).isSome := by
  induction count generalizing input with
  | zero => rfl
  | succ count ih =>
      cases hp : PrefixCode.parseNat input with
      | none => simp [ValidatedFields.check, PrefixCode.parseItems, transitionCode, hp]
      | some parsed =>
          obtain ⟨value, rest⟩ := parsed
          cases hd : decodeTransition n value with
          | none =>
              have hnot : ¬ value < 12 * (n + 2) := by
                simpa [hd] using (decodeTransition_isSome_iff n value).symm
              simp [ValidatedFields.check, PrefixCode.parseItems, transitionCode, hp, hd, hnot]
          | some tr =>
              have hlt : value < 12 * (n + 2) :=
                (decodeTransition_isSome_iff n value).mp (by simp [hd])
              have htr : (transitionCode n).parse input = some (tr, rest) := by
                simp [transitionCode, hp, hd]
              simp only [ValidatedFields.check, hp, hlt, decide_true, Bool.true_and, ih]
              change _ = (((transitionCode n).parse input).bind (fun p =>
                (PrefixCode.parseItems (transitionCode n) count p.2).bind (fun q =>
                  some (p.1 :: q.1, q.2)))).isSome
              rw [htr]
              change _ = ((PrefixCode.parseItems (transitionCode n) count rest).bind
                (fun q => some (tr :: q.1, q.2))).isSome
              cases PrefixCode.parseItems (transitionCode n) count rest <;> rfl

/-- Semantic checking of the declared payload length, with a concrete total
    step bound for the fixed machine. -/
theorem transition_fields_run (n count gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * (count + 12 * (n + 2) + gap + input.length + 4) *
        (count + 12 * (n + 2) + gap + input.length + 4) ∧
      steps ValidatedFields.machine ⟨.running ValidatedFields.machine.start,
        ValidatedFields.layout 0 count (12 * (n + 2)) gap
          (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if (PrefixCode.parseItems (transitionCode n) count input).isSome then .accept else .reject),
          ValidatedFields.resultTape 0 count (12 * (n + 2)) gap input leftFrame rightFrame⟩ := by
  simpa only [transition_fields_check_eq_parse] using
    ValidatedFields.traverse_quadratic count (12 * (n + 2)) gap input leftFrame rightFrame

theorem transition_fields_accepts_iff (n count gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) :
    (∃ k, (steps ValidatedFields.machine ⟨.running ValidatedFields.machine.start,
      ValidatedFields.layout 0 count (12 * (n + 2)) gap
        (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k).state = .halted .accept) ↔
      (PrefixCode.parseItems (transitionCode n) count input).isSome = true := by
  rw [ValidatedFields.accepts_iff, transition_fields_check_eq_parse]

/-- The final bound is intact behind the new cursor; the item counter is
    exhausted and the payload gap equals exactly the consumed encoding length. -/
theorem parsed_transition_fields (n count gap : Nat) (input suffix : BitString)
    (transitions : List (Transition n)) (leftFrame rightFrame : List Symbol)
    (hparse : PrefixCode.parseItems (transitionCode n) count input = some (transitions, suffix)) :
    ∃ k, k ≤ 2 * (count + 12 * (n + 2) + gap + input.length + 4) *
        (count + 12 * (n + 2) + gap + input.length + 4) ∧
      steps ValidatedFields.machine ⟨.running ValidatedFields.machine.start,
        ValidatedFields.layout 0 count (12 * (n + 2)) gap
          (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted .accept, ValidatedFields.exitTape count (12 * (n + 2))
          (gap + (PrefixCode.encodeItems (transitionCode n) transitions).length)
          (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ := by
  obtain ⟨k, hk, ht⟩ := transition_fields_run n count gap input leftFrame rightFrame
  have hout := ValidatedFields.resultTape_success (transitionCode n) encodeTransition (12 * (n + 2))
    (by intro tr; rfl) (by
      intro tr
      exact (decodeTransition_isSome_iff n (encodeTransition tr)).mp
        (by rw [encodeTransition_decode]; rfl))
    0 count gap input transitions suffix leftFrame rightFrame hparse
  exact ⟨k, hk, by simpa only [hparse, Option.isSome_some, ↓reduceIte, hout, Nat.zero_add] using ht⟩

end PNP.Complexity.UniversalBoundedNP
