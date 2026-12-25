import PNP.Complexity.ConstructedTransitionList
import PNP.TM.GapValidatedList

/-! Two adjacent semantic transition lists reuse the same validity bound.
The second call starts at the first call's actual unused suffix and includes
return travel, selective allocation, and counter preparation across its gap. -/

namespace PNP.Complexity.TransitionListPair

open PNP.Strings PNP.TM PNP.TM.Encoding UniversalBoundedNP

def code (n : Nat) : PrefixCode (List (Transition n) × List (Transition n)) :=
  (transitionCode n).list.prod (transitionCode n).list

def check (n : Nat) (input : BitString) : Bool :=
  match (transitionCode n).list.parse input with
  | none => false
  | some (_, suffix) => ((transitionCode n).list.parse suffix).isSome

theorem check_eq_parse (n : Nat) (input : BitString) :
    check n input = ((code n).parse input).isSome := by
  cases hp : (transitionCode n).list.parse input with
  | none => simp [check, code, PrefixCode.prod, hp]
  | some parsed =>
      obtain ⟨values, suffix⟩ := parsed
      cases hs : (transitionCode n).list.parse suffix <;> simp [check, code, PrefixCode.prod, hp, hs]

def gapSize (n : Nat) (values : List (Transition n)) : Nat :=
  (PrefixCode.encodeItems (transitionCode n) values).length

def betweenFrame (n : Nat) (values : List (Transition n)) (leftFrame : List Symbol) : List Symbol :=
  List.replicate values.length .zero ++ .mark :: CounterPrepare.copyFrame (12 * (n + 2)) values.length leftFrame

theorem gap_check_eq_parse (n : Nat) (input : BitString) :
    GapValidatedList.check (12 * (n + 2)) input = ((transitionCode n).list.parse input).isSome :=
  ConstructedTransitionList.list_check_eq_parse n input

theorem first_exit (n : Nat) (input suffix : BitString) (values : List (Transition n))
    (leftFrame : List Symbol) (hp : (transitionCode n).list.parse input = some (values, suffix)) :
    ValidatedList.resultTape (12 * (n + 2)) input leftFrame =
      GapValidatedList.resumeTape (12 * (n + 2)) (gapSize n values) suffix (betweenFrame n values leftFrame) := by
  rw [ConstructedTransitionList.list_result_success n input suffix values leftFrame hp]
  rfl

theorem gap_result_success (n gap : Nat) (input suffix : BitString) (values : List (Transition n))
    (leftFrame : List Symbol) (hp : (transitionCode n).list.parse input = some (values, suffix)) :
    GapValidatedList.resultTape (12 * (n + 2)) gap input leftFrame =
      ValidatedFields.exitTape values.length (12 * (n + 2)) (gapSize n values)
        (suffix.map bitToSymbol ++ [.blank]) (GapCounterPrepare.copyFrame (12 * (n + 2)) gap values.length leftFrame) := by
  obtain ⟨payload, hh, hi, _⟩ := PrefixCode.list_parse_header (transitionCode n) hp
  have ht := ValidatedFields.resultTape_success (transitionCode n) encodeTransition (12 * (n + 2))
    (by intro tr; rfl) (by
      intro tr
      exact (decodeTransition_isSome_iff n (encodeTransition tr)).mp (by rw [encodeTransition_decode]; rfl))
    0 values.length 0 payload values suffix (GapCounterPrepare.copyFrame (12 * (n + 2)) gap values.length leftFrame) [] hi
  simpa only [GapValidatedList.resultTape, hh, gapSize, Nat.zero_add] using ht

def machine : TM 119 := seq ValidatedList.machine GapValidatedList.nextMachine

def resultTape (n : Nat) (input : BitString) (leftFrame : List Symbol) : Tape :=
  match (transitionCode n).list.parse input with
  | none => ValidatedList.resultTape (12 * (n + 2)) input leftFrame
  | some (values, suffix) => GapValidatedList.resultTape (12 * (n + 2)) (gapSize n values) suffix
      (betweenFrame n values leftFrame)

theorem run (n : Nat) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ 16 * (12 * (n + 2) + input.length + 5) * (12 * (n + 2) + input.length + 5) ∧
      steps machine ⟨.running machine.start, CounterPrepare.inputTape (12 * (n + 2)) input leftFrame⟩ k =
        ⟨.halted (if check n input then .accept else .reject), resultTape n input leftFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := ValidatedList.run (12 * (n + 2)) input leftFrame
  rw [ConstructedTransitionList.list_check_eq_parse] at ht
  cases hp : (transitionCode n).list.parse input with
  | none =>
      simp only [hp] at ht
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject ValidatedList.machine GapValidatedList.nextMachine _ _ i ht
      refine ⟨k, Nat.le_trans (Nat.le_trans hk hi) ?_, by simpa only [check, resultTape, hp] using hu⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 16))
  | some parsed =>
      obtain ⟨values, suffix⟩ := parsed
      simp only [hp, Option.isSome_some, ↓reduceIte, first_exit n input suffix values leftFrame hp] at ht
      obtain ⟨j, hj, hu⟩ := GapValidatedList.next_run (12 * (n + 2)) (gapSize n values) suffix (betweenFrame n values leftFrame)
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs ValidatedList.machine GapValidatedList.nextMachine _ _ _ i j
        (if GapValidatedList.check (12 * (n + 2)) suffix then .accept else .reject) ht hu
      have hlen := PrefixCode.parsed_length (transitionCode n).list hp
      change (PrefixCode.encodeNat values.length ++ PrefixCode.encodeItems (transitionCode n) values).length + suffix.length = input.length at hlen
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      have hgap : gapSize n values + suffix.length ≤ input.length := by unfold gapSize; omega
      have hm := Nat.mul_le_mul
        (show 10 * (12 * (n + 2) + gapSize n values + suffix.length + 5) ≤ 10 * (12 * (n + 2) + input.length + 5) by omega)
        (show 12 * (n + 2) + gapSize n values + suffix.length + 5 ≤ 12 * (n + 2) + input.length + 5 by omega)
      have hsum := Nat.add_le_add hi (Nat.le_trans hj hm)
      refine ⟨k, Nat.le_trans hk ?_, by simpa only [check, resultTape, hp, gap_check_eq_parse] using hv⟩
      simp only [Nat.mul_assoc] at hsum ⊢
      omega

theorem result_keepsFrames (n : Nat) (input : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (resultTape n input leftFrame) := by
  cases hp : (transitionCode n).list.parse input with
  | none => simpa only [resultTape, hp] using ValidatedList.result_keepsFrames (12 * (n + 2)) input leftFrame
  | some parsed =>
      obtain ⟨values, suffix⟩ := parsed
      have h := GapValidatedList.result_keepsFrames (12 * (n + 2)) (gapSize n values) suffix (betweenFrame n values leftFrame)
      have h' := ValidatedFields.keepsFrames_outer values.length 0
        (CounterPrepare.copyFrame (12 * (n + 2)) values.length leftFrame) [] _ h
      simpa only [resultTape, hp] using CounterPrepare.keepsFrames_outer (12 * (n + 2)) values.length leftFrame _ h'

theorem parsed_result (n : Nat) (input middle suffix : BitString) (first second : List (Transition n))
    (leftFrame : List Symbol)
    (hfirst : (transitionCode n).list.parse input = some (first, middle))
    (hsecond : (transitionCode n).list.parse middle = some (second, suffix)) :
    resultTape n input leftFrame =
      ValidatedFields.exitTape second.length (12 * (n + 2)) (gapSize n second) (suffix.map bitToSymbol ++ [.blank])
        (GapCounterPrepare.copyFrame (12 * (n + 2)) (gapSize n first) second.length (betweenFrame n first leftFrame)) := by
  simp only [resultTape, hfirst, gap_result_success n (gapSize n first) middle suffix second _ hsecond]

theorem accepts_iff (n : Nat) (input : BitString) (leftFrame : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start, CounterPrepare.inputTape (12 * (n + 2)) input leftFrame⟩ k).state = .halted .accept) ↔
      ((code n).parse input).isSome = true := by
  obtain ⟨k, _, ht⟩ := run n input leftFrame
  rw [← check_eq_parse]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : check n input = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

end PNP.Complexity.TransitionListPair
