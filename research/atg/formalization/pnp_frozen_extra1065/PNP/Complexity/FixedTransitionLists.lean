import PNP.Complexity.TransitionListPair
import PNP.TM.Repeat

/-! A fixed number of successive semantic-list calls, including all rejecting
exits. The repetition count is compiled into control; the row parser uses
three. Each successful call carries its restored bound and exact new frame
to the next call. This is not an input-dependent row-count loop. -/

namespace PNP.Complexity.FixedTransitionLists

open PNP.Strings PNP.TM PNP.TM.Encoding UniversalBoundedNP
open TransitionListPair (gapSize)

def machine (count : Nat) : TM (Repeat.size 61 count) :=
  Repeat.machine GapValidatedList.nextMachine count

def nextFrame (n gap : Nat) (values : List (Transition n)) (leftFrame : List Symbol) : List Symbol :=
  List.replicate values.length .zero ++ .mark :: GapCounterPrepare.copyFrame (12 * (n + 2)) gap values.length leftFrame

theorem next_exit (n gap : Nat) (input suffix : BitString) (values : List (Transition n))
    (leftFrame : List Symbol) (hp : (transitionCode n).list.parse input = some (values, suffix)) :
    GapValidatedList.resultTape (12 * (n + 2)) gap input leftFrame =
      GapValidatedList.resumeTape (12 * (n + 2)) (gapSize n values) suffix (nextFrame n gap values leftFrame) := by
  rw [TransitionListPair.gap_result_success n gap input suffix values leftFrame hp]
  rfl

def check (n : Nat) : Nat → BitString → Bool
  | 0, _ => true
  | count + 1, input => match (transitionCode n).list.parse input with
    | none => false
    | some (_, suffix) => check n count suffix

def resultTape (n : Nat) : Nat → Nat → BitString → List Symbol → Tape
  | 0, gap, input, leftFrame => GapValidatedList.resumeTape (12 * (n + 2)) gap input leftFrame
  | count + 1, gap, input, leftFrame => match (transitionCode n).list.parse input with
    | none => GapValidatedList.resultTape (12 * (n + 2)) gap input leftFrame
    | some (values, suffix) => resultTape n count (gapSize n values) suffix (nextFrame n gap values leftFrame)

theorem check_eq_parse (n count : Nat) (input : BitString) :
    check n count input = (PrefixCode.parseItems (transitionCode n).list count input).isSome := by
  induction count generalizing input with
  | zero => rfl
  | succ count ih =>
      cases hp : (transitionCode n).list.parse input with
      | none => simp [check, PrefixCode.parseItems, hp]
      | some parsed =>
          obtain ⟨values, suffix⟩ := parsed
          simp only [check, hp, ih, PrefixCode.parseItems]
          change _ = ((PrefixCode.parseItems (transitionCode n).list count suffix).bind
            (fun p => some (values :: p.1, p.2))).isSome
          cases PrefixCode.parseItems (transitionCode n).list count suffix <;> rfl

theorem parsed_span (n : Nat) (input suffix : BitString) (values : List (Transition n))
    (hp : (transitionCode n).list.parse input = some (values, suffix)) :
    gapSize n values + suffix.length ≤ input.length := by
  have hlen := PrefixCode.parsed_length (transitionCode n).list hp
  change (PrefixCode.encodeNat values.length ++ PrefixCode.encodeItems (transitionCode n) values).length + suffix.length = input.length at hlen
  simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
  unfold gapSize
  omega

theorem run (n count gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    ∃ k, k ≤ (10 * count + 1) * (12 * (n + 2) + gap + input.length + 5) * (12 * (n + 2) + gap + input.length + 5) ∧
      steps (machine count) ⟨.running (machine count).start, GapValidatedList.resumeTape (12 * (n + 2)) gap input leftFrame⟩ k =
        ⟨.halted (if check n count input then .accept else .reject), resultTape n count gap input leftFrame⟩ := by
  induction count generalizing gap input leftFrame with
  | zero =>
      refine ⟨1, ?_, ?_⟩
      · have h := Nat.mul_le_mul (show 1 ≤ 12 * (n + 2) + gap + input.length + 5 by omega)
          (show 1 ≤ 12 * (n + 2) + gap + input.length + 5 by omega)
        simpa using h
      · cases input <;> rfl
  | succ count ih =>
      obtain ⟨i, hi, ht⟩ := GapValidatedList.next_run (12 * (n + 2)) gap input leftFrame
      rw [TransitionListPair.gap_check_eq_parse] at ht
      cases hp : (transitionCode n).list.parse input with
      | none =>
          simp only [hp] at ht
          obtain ⟨k, hk, hu⟩ := seq_bounded_reject GapValidatedList.nextMachine (machine count) _ _ i ht
          refine ⟨k, Nat.le_trans (Nat.le_trans hk hi) ?_, by simpa only [machine, Repeat.machine, check, resultTape, hp] using hu⟩
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 10 ≤ 10 * (count + 1) + 1))
      | some parsed =>
          obtain ⟨values, suffix⟩ := parsed
          simp only [hp, Option.isSome_some, ↓reduceIte, next_exit n gap input suffix values leftFrame hp] at ht
          obtain ⟨j, hj, hu⟩ := ih (gapSize n values) suffix (nextFrame n gap values leftFrame)
          obtain ⟨k, hk, hv⟩ := seq_bounded_runs GapValidatedList.nextMachine (machine count) _ _ _ i j
            (if check n count suffix then .accept else .reject) ht hu
          have hspan := parsed_span n input suffix values hp
          have hm := Nat.mul_le_mul
            (Nat.mul_le_mul_left (10 * count + 1)
              (show 12 * (n + 2) + gapSize n values + suffix.length + 5 ≤ 12 * (n + 2) + gap + input.length + 5 by omega))
            (show 12 * (n + 2) + gapSize n values + suffix.length + 5 ≤ 12 * (n + 2) + gap + input.length + 5 by omega)
          have hsum := Nat.add_le_add hi (Nat.le_trans hj hm)
          refine ⟨k, Nat.le_trans hk ?_, by simpa only [machine, Repeat.machine, check, resultTape, hp] using hv⟩
          have heq : 10 * (12 * (n + 2) + gap + input.length + 5) * (12 * (n + 2) + gap + input.length + 5) +
              (10 * count + 1) * (12 * (n + 2) + gap + input.length + 5) * (12 * (n + 2) + gap + input.length + 5) =
              (10 * (count + 1) + 1) * (12 * (n + 2) + gap + input.length + 5) * (12 * (n + 2) + gap + input.length + 5) := by
            rw [← Nat.add_mul, ← Nat.add_mul]
            congr 2
            omega
          rwa [heq] at hsum

theorem nextFrame_keeps_outer (n gap : Nat) (values : List (Transition n)) (leftFrame : List Symbol) (tape : Tape)
    (h : UnaryLookup.KeepsFrames (nextFrame n gap values leftFrame) [] tape) :
    UnaryLookup.KeepsFrames leftFrame [] tape := by
  have h' := ValidatedFields.keepsFrames_outer values.length 0
    (GapCounterPrepare.copyFrame (12 * (n + 2)) gap values.length leftFrame) [] tape h
  exact GapCounterPrepare.keepsFrames_outer (12 * (n + 2)) gap values.length leftFrame tape h'

theorem result_keepsFrames (n count gap : Nat) (input : BitString) (leftFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame [] (resultTape n count gap input leftFrame) := by
  induction count generalizing gap input leftFrame with
  | zero =>
      refine ⟨.mark :: (List.replicate gap .blank ++ List.replicate (12 * (n + 2)) .one), input.map bitToSymbol, ?_, ?_⟩
      · cases input <;> simp [resultTape, GapValidatedList.resumeTape, SegmentScan.fromRight, List.append_assoc]
      · cases input <;> rfl
  | succ count ih =>
      cases hp : (transitionCode n).list.parse input with
      | none => simpa only [resultTape, hp] using GapValidatedList.result_keepsFrames (12 * (n + 2)) gap input leftFrame
      | some parsed =>
          obtain ⟨values, suffix⟩ := parsed
          simpa only [resultTape, hp] using nextFrame_keeps_outer n gap values leftFrame _
            (ih (gapSize n values) suffix (nextFrame n gap values leftFrame))

def parsedTape (n : Nat) : Nat → List (List (Transition n)) → BitString → List Symbol → Tape
  | gap, [], suffix, leftFrame => GapValidatedList.resumeTape (12 * (n + 2)) gap suffix leftFrame
  | gap, values :: rest, suffix, leftFrame => parsedTape n (gapSize n values) rest suffix (nextFrame n gap values leftFrame)

theorem result_success (n count gap : Nat) (input suffix : BitString) (values : List (List (Transition n)))
    (leftFrame : List Symbol)
    (hp : PrefixCode.parseItems (transitionCode n).list count input = some (values, suffix)) :
    resultTape n count gap input leftFrame = parsedTape n gap values suffix leftFrame := by
  induction count generalizing gap input values leftFrame with
  | zero => cases Option.some.inj hp; rfl
  | succ count ih =>
      obtain ⟨⟨first, middle⟩, hf, hrest⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨⟨rest, tail⟩, hr, heq⟩ := Option.bind_eq_some_iff.mp hrest
      cases Option.some.inj heq
      simpa only [resultTape, hf, parsedTape] using ih (gapSize n first) middle rest (nextFrame n gap first leftFrame) hr

theorem parsedTape_output (n gap : Nat) (values : List (List (Transition n))) (suffix : BitString) (leftFrame : List Symbol) :
    readOutput (parsedTape n gap values suffix leftFrame) = some suffix := by
  induction values generalizing gap leftFrame with
  | nil =>
      have ht : (parsedTape n gap [] suffix leftFrame).head :: (parsedTape n gap [] suffix leftFrame).right =
          suffix.map bitToSymbol ++ [.blank] := by cases suffix <;> rfl
      rw [readOutput, ht]
      exact readBits_map_blank suffix []
  | cons first rest ih => exact ih (gapSize n first) (nextFrame n gap first leftFrame)

theorem nextFrame_length (n gap : Nat) (values : List (Transition n)) (leftFrame : List Symbol) :
    (nextFrame n gap values leftFrame).length = leftFrame.length + 12 * (n + 2) + gap + 2 * values.length + 3 := by
  simp [nextFrame, GapCounterPrepare.copyFrame, GapCounterPrepare.pair_length]
  omega

/-- The retained workspace grows linearly in the consumed encoding for a fixed
    number of calls. This counts the old copied counters as well as the last gap. -/
theorem parsedTape_left_bound (n gap : Nat) (values : List (List (Transition n))) (suffix : BitString) (leftFrame : List Symbol) :
    (parsedTape n gap values suffix leftFrame).left.length ≤ leftFrame.length +
      (values.length + 1) * (12 * (n + 2) + 2) + gap +
      2 * (PrefixCode.encodeItems (transitionCode n).list values).length := by
  induction values generalizing gap leftFrame with
  | nil =>
      have ht : (parsedTape n gap [] suffix leftFrame).left =
          .mark :: (List.replicate gap .blank ++ List.replicate (12 * (n + 2)) .one ++ .mark :: leftFrame) := by
        cases suffix <;> rfl
      rw [ht]
      simp [PrefixCode.encodeItems]
      omega
  | cons first rest ih =>
      have h := ih (gapSize n first) (nextFrame n gap first leftFrame)
      rw [nextFrame_length] at h
      change (parsedTape n (gapSize n first) rest suffix (nextFrame n gap first leftFrame)).left.length ≤ _
      simp only [PrefixCode.encodeItems, List.length_append, List.length_cons]
      change _ ≤ leftFrame.length + (rest.length + 1 + 1) * (12 * (n + 2) + 2) + gap +
        2 * ((PrefixCode.encodeNat first.length ++ PrefixCode.encodeItems (transitionCode n) first).length +
          (PrefixCode.encodeItems (transitionCode n).list rest).length)
      simp only [List.length_append, PrefixCode.encodeNat_length, Nat.add_mul, Nat.one_mul]
      unfold gapSize at h ⊢
      simp only [Nat.add_mul, Nat.one_mul] at h
      omega

end PNP.Complexity.FixedTransitionLists
