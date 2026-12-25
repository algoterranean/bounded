import PNP.TM.CountedFields
import PNP.TM.UnaryHeader
import PNP.TM.BoundedComposition

/-!
# Parse and traverse a counted unary list on tape

The header parser writes a cursor mark in place of its zero delimiter. Its
exact exit feeds the four-state field traversal, producing one six-state
machine. Acceptance leaves the head on the unused suffix and a new anchor
immediately behind it, so the next counted list has a usable entry layout.

This implements the syntax of `PrefixCode.nat.list`. It checks field counts
and unary termination, but not semantic restrictions on transition codes.
-/

namespace PNP.TM.CountedList

open PNP.Strings PNP.Complexity SegmentScan

def headerMachine : TM 2 := UnaryHeader.machineWithSeparator .mark

def machine : TM 6 := seq headerMachine CountedFields.machine

def inputTape (input : BitString) (leftFrame rightFrame : List Symbol) : Tape :=
  UnaryHeader.inputTape [] input leftFrame rightFrame

def timePolynomial : Polynomial := [20, 14, 2]

theorem timePolynomial_eval (n : Nat) :
    Polynomial.eval timePolynomial n = 2 * n + 2 + 2 * (n + 3) * (n + 3) := by
  simp [timePolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul,
    Nat.mul_comm n 2, Nat.mul_left_comm n 2, Nat.mul_assoc]
  omega

theorem prepare_run (input payload : BitString) (count : Nat) (leftFrame rightFrame : List Symbol)
    (h : PrefixCode.parseNat input = some (count, payload)) :
    steps headerMachine ⟨.running headerMachine.start, inputTape input leftFrame rightFrame⟩
      (2 * count + 2) =
      ⟨.halted .accept,
        CountedFields.layout 0 count 0 (payload.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ := by
  have ht := UnaryHeader.parse_exact_with_separator .mark [] (by simp [UnaryHeader.ValidLead]) count
    (payload.map bitToSymbol ++ .blank :: rightFrame) leftFrame
  rw [← PrefixCode.parseNat_reconstruct input count payload h, inputTape, UnaryHeader.inputTape]
  simpa [PrefixCode.encodeNat, List.map_append, List.map_replicate, bitToSymbol,
    CountedFields.layout, List.append_assoc] using ht

theorem prepare_reject (input : BitString) (leftFrame rightFrame : List Symbol)
    (h : PrefixCode.parseNat input = none) :
    steps headerMachine ⟨.running headerMachine.start, inputTape input leftFrame rightFrame⟩
      (input.length + 1) =
      ⟨.halted .reject, fromRight ((input.map bitToSymbol).reverse ++ .mark :: leftFrame)
        (.blank :: rightFrame)⟩ := by
  have hbits := congrArg (List.map bitToSymbol) ((PrefixCode.parseNat_none_iff input).mp h)
  simp only [List.map_replicate, bitToSymbol] at hbits
  simpa [inputTape, UnaryHeader.inputTape, hbits] using
    UnaryHeader.reject_exact_with_separator .mark input.length (.mark :: leftFrame)
      rightFrame .blank (Or.inl rfl)

def resultTape (input : BitString) (leftFrame rightFrame : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => fromRight ((input.map bitToSymbol).reverse ++ .mark :: leftFrame) (.blank :: rightFrame)
  | some (count, payload) => CountedFields.resultTape 0 count 0 payload leftFrame rightFrame

theorem resultTape_keepsFrames (input : BitString) (leftFrame rightFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame rightFrame (resultTape input leftFrame rightFrame) := by
  cases h : PrefixCode.parseNat input with
  | none => exact ⟨(input.map bitToSymbol).reverse, [], by simp [resultTape, h, fromRight],
      by simp [resultTape, h, fromRight]⟩
  | some parsed =>
      obtain ⟨count, payload⟩ := parsed
      simpa only [resultTape, h] using
        CountedFields.resultTape_keepsFrames 0 count 0 payload leftFrame rightFrame

/-- Total syntax validation and traversal, including missing headers/fields. -/
theorem list_run (input : BitString) (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine ⟨.running machine.start, inputTape input leftFrame rightFrame⟩ k =
        ⟨.halted (if (PrefixCode.nat.list.parse input).isSome then .accept else .reject),
          resultTape input leftFrame rightFrame⟩ := by
  cases h : PrefixCode.parseNat input with
  | none =>
      obtain ⟨k, hk, ht⟩ := seq_bounded_reject headerMachine CountedFields.machine
        (inputTape input leftFrame rightFrame) _ (input.length + 1) (prepare_reject input leftFrame rightFrame h)
      refine ⟨k, ?_, ?_⟩
      · rw [timePolynomial_eval]
        omega
      · simpa [PrefixCode.list, h, resultTape] using ht
  | some parsed =>
      obtain ⟨count, payload⟩ := parsed
      obtain ⟨j, hj, ht⟩ := CountedFields.traverse_quadratic count payload leftFrame rightFrame
      obtain ⟨k, hk, hrun⟩ := seq_bounded_runs headerMachine CountedFields.machine
        (inputTape input leftFrame rightFrame)
        (CountedFields.layout 0 count 0 (payload.map bitToSymbol ++ .blank :: rightFrame) leftFrame)
        (CountedFields.resultTape 0 count 0 payload leftFrame rightFrame) (2 * count + 2) j
        (if (PrefixCode.parseItems PrefixCode.nat count payload).isSome then .accept else .reject)
        (prepare_run input payload count leftFrame rightFrame h) ht
      have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input count payload h)
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      have hsize : count + payload.length + 3 ≤ input.length + 3 := by omega
      have hquad := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsize) hsize
      refine ⟨k, ?_, ?_⟩
      · rw [timePolynomial_eval]
        have hsum := Nat.add_le_add (show 2 * count + 2 ≤ 2 * input.length + 2 by omega) hquad
        omega
      · simpa [PrefixCode.list, h, resultTape] using hrun

/-- The crossed-off counter and erased payload become protected left workspace
    for a subsequent call starting at the unused suffix. -/
def nextFrame (values : List Nat) (leftFrame : List Symbol) : List Symbol :=
  List.replicate (PrefixCode.encodeItems PrefixCode.nat values).length .blank ++
    List.replicate values.length .zero ++ .mark :: leftFrame

theorem resultTape_success (input suffix : BitString) (values : List Nat)
    (leftFrame rightFrame : List Symbol)
    (h : PrefixCode.nat.list.parse input = some (values, suffix)) :
    resultTape input leftFrame rightFrame = inputTape suffix (nextFrame values leftFrame) rightFrame := by
  obtain ⟨payload, hh, hi, _⟩ := PrefixCode.list_parse_header PrefixCode.nat h
  simp only [resultTape, hh]
  rw [CountedFields.resultTape_success 0 values.length 0 payload values suffix leftFrame rightFrame hi]
  simp [inputTape, UnaryHeader.inputTape, nextFrame, CountedFields.finishedTape]

/-- Successful parsing gives an exact next-call layout, not just suffix bytes. -/
theorem parsed_run (input suffix : BitString) (values : List Nat) (leftFrame rightFrame : List Symbol)
    (h : PrefixCode.nat.list.parse input = some (values, suffix)) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps machine ⟨.running machine.start, inputTape input leftFrame rightFrame⟩ k =
        ⟨.halted .accept, inputTape suffix (nextFrame values leftFrame) rightFrame⟩ := by
  obtain ⟨k, hk, ht⟩ := list_run input leftFrame rightFrame
  exact ⟨k, hk, by simpa only [h, resultTape_success input suffix values leftFrame rightFrame h] using ht⟩

theorem accepts_iff (input : BitString) (leftFrame rightFrame : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start, inputTape input leftFrame rightFrame⟩ k).state =
      .halted .accept) ↔ (PrefixCode.nat.list.parse input).isSome = true := by
  obtain ⟨k, _, ht⟩ := list_run input leftFrame rightFrame
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : (PrefixCode.nat.list.parse input).isSome = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

def pairMachine : TM 12 := seq machine machine

/-- Two adjacent lists run in one machine. After a valid first list, the
    second run may accept or reject; no external cursor reset is supplied. -/
theorem pair_run (input middle : BitString) (values : List Nat)
    (leftFrame rightFrame : List Symbol)
    (hfirst : PrefixCode.nat.list.parse input = some (values, middle)) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length + Polynomial.eval timePolynomial middle.length ∧
      steps pairMachine ⟨.running pairMachine.start, inputTape input leftFrame rightFrame⟩ k =
        ⟨.halted (if (PrefixCode.nat.list.parse middle).isSome then .accept else .reject),
          resultTape middle (nextFrame values leftFrame) rightFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := parsed_run input middle values leftFrame rightFrame hfirst
  obtain ⟨j, hj, hu⟩ := list_run middle (nextFrame values leftFrame) rightFrame
  obtain ⟨k, hk, hrun⟩ := seq_bounded_runs machine machine (inputTape input leftFrame rightFrame)
    (inputTape middle (nextFrame values leftFrame) rightFrame)
    (resultTape middle (nextFrame values leftFrame) rightFrame) i j
    (if (PrefixCode.nat.list.parse middle).isSome then .accept else .reject) ht hu
  exact ⟨k, Nat.le_trans hk (Nat.add_le_add hi hj), hrun⟩

end PNP.TM.CountedList
