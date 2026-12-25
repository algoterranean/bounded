import PNP.Complexity.RowCounterSetup
import PNP.Complexity.UnaryHeaderCheck
import PNP.Complexity.TransitionRows

/-! A fixed Turing machine recognizes canonical machine-description prefixes
from ordinary binary input. The original input survives either outcome. -/

namespace PNP.Complexity.MachineDescriptionCheck

open PNP.Strings PNP.TM PNP.TM.Encoding UniversalBoundedNP
open TransitionRowCounter (layout)

def rowsMachine : TM 391 := seq (UnaryHeaderCheck.machine false) TransitionRows.machine
def tailMachine : TM 497 := seq (UnaryHeaderCheck.machine true) rowsMachine
def machine : TM 769 := seq RowCounterSetup.machine tailMachine
def rawMachine : TM 809 := seq InputBackup.machine machine

def rowsCheck (n : Nat) (input : BitString) : Bool :=
  match PrefixCode.parseNat input with
  | none => false
  | some (count, body) => decide (count = n) && TransitionRows.check n n body

def tailCheck (n : Nat) (input : BitString) : Bool :=
  match PrefixCode.parseNat input with
  | none => false
  | some (start, table) => decide (start < n) && rowsCheck n table

def check (input : BitString) : Bool :=
  match PrefixCode.parseNat input with
  | none => false
  | some (n, rest) => tailCheck n rest

def rowsResult (n gap : Nat) (input : BitString) (older : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => UnaryHeaderCheck.resultTape false (12 * (n + 2)) gap 0 n input [] older
  | some (count, body) => if count = n then
      TransitionRows.resultTape n 0 n (gap + count + 1) body [] older
    else UnaryHeaderCheck.resultTape false (12 * (n + 2)) gap 0 n input [] older

def tailResult (n gap : Nat) (input : BitString) (older : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => UnaryHeaderCheck.resultTape true (12 * (n + 2)) gap 0 n input [] older
  | some (start, table) => if start < n then rowsResult n (gap + start + 1) table older
    else UnaryHeaderCheck.resultTape true (12 * (n + 2)) gap 0 n input [] older

def resultTape (input : BitString) (older : List Symbol) : Tape :=
  match PrefixCode.parseNat input with
  | none => StateBound.rejectTape input older
  | some (n, rest) => tailResult n 0 rest older

def size (n gap : Nat) (input : BitString) : Nat := 12 * (n + 2) + gap + input.length + n + 5

theorem size_after_header (n gap value : Nat) (input suffix : BitString)
    (hp : PrefixCode.parseNat input = some (value, suffix)) :
    size n (gap + value + 1) suffix = size n gap input := by
  have h := congrArg List.length (PrefixCode.parseNat_reconstruct input value suffix hp)
  simp only [List.length_append, PrefixCode.encodeNat_length] at h
  unfold size
  omega

private theorem square_cost (n gap : Nat) (input : BitString) :
    10 * size n gap input * size n gap input ≤ size n gap input * size n gap input * size n gap input := by
  have h := Nat.mul_le_mul_right (size n gap input * size n gap input)
    (show 10 ≤ size n gap input by unfold size; omega)
  simpa only [Nat.mul_assoc] using h

private theorem header_run (strict : Bool) (n gap : Nat) (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ size n gap input * size n gap input * size n gap input ∧
      steps (UnaryHeaderCheck.machine strict)
        ⟨.running (UnaryHeaderCheck.machine strict).start, layout (12 * (n + 2)) gap 0 n input [] older⟩ k =
        ⟨.halted (if UnaryHeaderCheck.check strict n input then .accept else .reject),
          UnaryHeaderCheck.resultTape strict (12 * (n + 2)) gap 0 n input [] older⟩ := by
  obtain ⟨k, hk, ht⟩ := UnaryHeaderCheck.run strict (12 * (n + 2)) gap 0 n input [] older (by omega) FrameRoutes.safe_nil
  have heq : UnaryHeaderCheck.inputSize (12 * (n + 2)) gap 0 n input [] = size n gap input := by
    unfold UnaryHeaderCheck.inputSize size; simp; omega
  rw [heq] at hk
  exact ⟨k, Nat.le_trans hk (square_cost n gap input), ht⟩

theorem rows_run (n gap : Nat) (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ 65 * size n gap input * size n gap input * size n gap input ∧
      steps rowsMachine ⟨.running rowsMachine.start, layout (12 * (n + 2)) gap 0 n input [] older⟩ k =
        ⟨.halted (if rowsCheck n input then .accept else .reject), rowsResult n gap input older⟩ := by
  obtain ⟨i, hi, ht⟩ := header_run false n gap input older
  by_cases hc : UnaryHeaderCheck.check false n input = true
  · obtain ⟨count, body, hp, hcount⟩ := (UnaryHeaderCheck.check_iff false n input).mp hc
    change count = n at hcount
    subst count
    rw [hc, if_pos rfl, UnaryHeaderCheck.result_success false (12 * (n + 2)) gap 0 n n input body [] older hp rfl] at ht
    simp only [Nat.zero_add] at ht
    obtain ⟨j, hj, hu⟩ := TransitionRows.run_cubic n 0 n (gap + n + 1) body [] older FrameRoutes.safe_nil
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs (UnaryHeaderCheck.machine false) TransitionRows.machine _ _ _ i j
      (if TransitionRows.check n n body then .accept else .reject) ht hu
    have heq : TransitionRows.inputSize n 0 n (gap + n + 1) body [] = size n gap input := by
      have hs := size_after_header n gap n input body hp
      simpa [TransitionRows.inputSize, size] using hs
    rw [heq] at hj
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.mul_assoc] at hi hj ⊢; omega
    · simpa only [rowsCheck, rowsResult, hp, decide_true, Bool.true_and, ↓reduceIte] using hv
  · have hcheck : rowsCheck n input = false := by
      cases hp : PrefixCode.parseNat input with
      | none => simp only [rowsCheck, hp]
      | some parsed => obtain ⟨count, body⟩ := parsed; simp_all [UnaryHeaderCheck.check, rowsCheck]
    have hresult : rowsResult n gap input older = UnaryHeaderCheck.resultTape false (12 * (n + 2)) gap 0 n input [] older := by
      cases hp : PrefixCode.parseNat input with
      | none => simp only [rowsResult, hp]
      | some parsed => obtain ⟨count, body⟩ := parsed; simp_all [UnaryHeaderCheck.check, rowsResult]
    simp only [hc] at ht
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject (UnaryHeaderCheck.machine false) TransitionRows.machine _ _ i ht
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.mul_assoc] at hi ⊢; omega
    · simpa only [hcheck, Bool.false_eq_true, ↓reduceIte, hresult] using hu

theorem tail_run (n gap : Nat) (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ 66 * size n gap input * size n gap input * size n gap input ∧
      steps tailMachine ⟨.running tailMachine.start, layout (12 * (n + 2)) gap 0 n input [] older⟩ k =
        ⟨.halted (if tailCheck n input then .accept else .reject), tailResult n gap input older⟩ := by
  obtain ⟨i, hi, ht⟩ := header_run true n gap input older
  by_cases hc : UnaryHeaderCheck.check true n input = true
  · obtain ⟨start, table, hp, hstart⟩ := (UnaryHeaderCheck.check_iff true n input).mp hc
    change start < n at hstart
    rw [hc, if_pos rfl, UnaryHeaderCheck.result_success true (12 * (n + 2)) gap 0 n start input table [] older hp hstart] at ht
    simp only [Nat.zero_add] at ht
    obtain ⟨j, hj, hu⟩ := rows_run n (gap + start + 1) table older
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs (UnaryHeaderCheck.machine true) rowsMachine _ _ _ i j
      (if rowsCheck n table then .accept else .reject) ht hu
    rw [size_after_header n gap start input table hp] at hj
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.mul_assoc] at hi hj ⊢; omega
    · simpa only [tailCheck, tailResult, hp, hstart, decide_true, Bool.true_and, ↓reduceIte] using hv
  · have hcheck : tailCheck n input = false := by
      cases hp : PrefixCode.parseNat input with
      | none => simp only [tailCheck, hp]
      | some parsed => obtain ⟨start, table⟩ := parsed; simp_all [UnaryHeaderCheck.check, tailCheck]; omega
    have hresult : tailResult n gap input older = UnaryHeaderCheck.resultTape true (12 * (n + 2)) gap 0 n input [] older := by
      cases hp : PrefixCode.parseNat input with
      | none => simp only [tailResult, hp]
      | some parsed => obtain ⟨start, table⟩ := parsed; simp_all [UnaryHeaderCheck.check, tailResult]; omega
    simp only [hc] at ht
    obtain ⟨k, hk, hu⟩ := seq_bounded_reject (UnaryHeaderCheck.machine true) rowsMachine _ _ i ht
    refine ⟨k, ?_, ?_⟩
    · simp only [Nat.mul_assoc] at hi ⊢; omega
    · simpa only [hcheck, Bool.false_eq_true, ↓reduceIte, hresult] using hu

theorem check_eq_parse (input : BitString) : check input = (parseMachine input).isSome := by
  cases hn : PrefixCode.parseNat input with
  | none => simp [check, parseMachine, hn]
  | some parsed =>
      obtain ⟨n, rest⟩ := parsed
      cases hs : PrefixCode.parseNat rest with
      | none => simp [check, tailCheck, parseMachine, hn, hs]
      | some parsed =>
          obtain ⟨start, table⟩ := parsed
          by_cases hstart : start < n
          · cases hc : PrefixCode.parseNat table with
            | none => simp [check, tailCheck, rowsCheck, parseMachine, PrefixCode.list, hn, hs, hstart, hc]
            | some parsed =>
                obtain ⟨count, body⟩ := parsed
                cases hr : PrefixCode.parseItems (rowCode n) count body with
                | none =>
                    by_cases heq : count = n
                    · subst count
                      simp [check, tailCheck, rowsCheck, TransitionRows.check, parseMachine, PrefixCode.list, hn, hs, hstart, hc, hr]
                    · simp [check, tailCheck, rowsCheck, parseMachine, PrefixCode.list, hn, hs, hstart, hc, hr, heq]
                | some parsed =>
                    obtain ⟨rows, suffix⟩ := parsed
                    have hlen := (PrefixCode.parseItems_spec (rowCode n) count body rows suffix hr).1
                    by_cases heq : count = n
                    · have hlen' : rows.length = n := hlen.trans heq
                      rw [heq] at hc hr
                      simp [check, tailCheck, rowsCheck, TransitionRows.check, parseMachine, PrefixCode.list, hn, hs, hstart, hc, hr, hlen']
                    · have hne : rows.length ≠ n := by omega
                      simp [check, tailCheck, rowsCheck, parseMachine, PrefixCode.list, hn, hs, hstart, hc, hr, heq, hne]
          · simp [check, tailCheck, parseMachine, hn, hs, hstart]

theorem size_raw (input rest : BitString) (n : Nat) (hp : PrefixCode.parseNat input = some (n, rest)) :
    size n 0 rest ≤ 13 * (input.length + 5) := by
  have h := congrArg List.length (PrefixCode.parseNat_reconstruct input n rest hp)
  simp only [List.length_append, PrefixCode.encodeNat_length] at h
  unfold size
  omega

private theorem cube_bound (a b : Nat) (h : a ≤ 13 * b) :
    66 * a * a * a ≤ 145002 * b * b * b := by
  have hc := Nat.mul_le_mul_left 66 (Nat.mul_le_mul (Nat.mul_le_mul h h) h)
  have heq : 66 * (13 * b * (13 * b) * (13 * b)) = 145002 * b * b * b := by
    change _ = (66 * 13 * 13 * 13) * b * b * b
    ac_rfl
  rw [heq] at hc
  simpa only [Nat.mul_assoc] using hc

theorem run (input : BitString) (older : List Symbol) :
    ∃ k, k ≤ 146000 * (input.length + 5) * (input.length + 5) * (input.length + 5) ∧
      steps machine ⟨.running machine.start, StateBound.inputTape input older⟩ k =
        ⟨.halted (if check input then .accept else .reject), resultTape input older⟩ := by
  obtain ⟨i, hi, ht⟩ := RowCounterSetup.run input older
  have hs := Nat.mul_le_mul_left (29 * (input.length + 5) * (input.length + 5))
    (show 1 ≤ input.length + 5 by omega)
  simp only [Nat.mul_one] at hs
  cases hp : PrefixCode.parseNat input with
  | none =>
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, RowCounterSetup.resultTape] at ht
      obtain ⟨k, hk, hu⟩ := seq_bounded_reject RowCounterSetup.machine tailMachine _ _ i ht
      refine ⟨k, ?_, ?_⟩
      · simp only [Nat.mul_assoc] at hi hs ⊢; omega
      · simpa only [check, resultTape, hp] using hu
  | some parsed =>
      obtain ⟨n, rest⟩ := parsed
      simp only [hp, Option.isSome_some, ↓reduceIte, RowCounterSetup.resultTape] at ht
      obtain ⟨j, hj, hu⟩ := tail_run n 0 rest older
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs RowCounterSetup.machine tailMachine _ _ _ i j
        (if tailCheck n rest then .accept else .reject) ht hu
      have hc := cube_bound (size n 0 rest) (input.length + 5) (size_raw input rest n hp)
      refine ⟨k, ?_, ?_⟩
      · simp only [Nat.mul_assoc] at hi hs hj hc ⊢; omega
      · simpa only [check, resultTape, hp] using hv

theorem raw_run (input : BitString) :
    ∃ k, k ≤ 150000 * (input.length + 5) * (input.length + 5) * (input.length + 5) ∧
      steps rawMachine (initConfig rawMachine input) k =
        ⟨.halted (if (parseMachine input).isSome then .accept else .reject), resultTape input (InputStateBound.sourceFrame input)⟩ := by
  obtain ⟨i, hi, ht⟩ := InputBackup.backup_run input
  rw [InputStateBound.backup_bound_layout] at ht
  obtain ⟨j, hj, hu⟩ := run input (InputStateBound.sourceFrame input)
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs InputBackup.machine machine _ _ _ i j
    (if check input then .accept else .reject) ht hu
  have hb : Polynomial.eval InputBackup.timePolynomial input.length ≤ 4 * (input.length + 5) * (input.length + 5) := by
    simp only [InputBackup.timePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_zero, Nat.add_zero,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have hs := Nat.mul_le_mul_left (4 * (input.length + 5) * (input.length + 5))
    (show 1 ≤ input.length + 5 by omega)
  simp only [Nat.mul_one] at hs
  refine ⟨k, ?_, ?_⟩
  · simp only [Nat.mul_assoc] at hb hs hj ⊢; omega
  · simpa only [check_eq_parse] using hv

def timePolynomial : Polynomial := [18750000, 11250000, 2250000, 150000]

theorem timePolynomial_eval (length : Nat) :
    Polynomial.eval timePolynomial length = 150000 * (length + 5) * (length + 5) * (length + 5) := by
  simp only [timePolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero,
    Nat.mul_left_comm, Nat.mul_comm, Nat.reduceMul]
  simp only [← Nat.mul_assoc]
  omega

theorem raw_polynomial_run (input : BitString) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      steps rawMachine (initConfig rawMachine input) k =
        ⟨.halted (if (parseMachine input).isSome then .accept else .reject), resultTape input (InputStateBound.sourceFrame input)⟩ := by
  simpa only [timePolynomial_eval] using raw_run input

theorem rowsResult_keepsFrames (n gap : Nat) (input : BitString) (older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (rowsResult n gap input older) := by
  cases hp : PrefixCode.parseNat input with
  | none => simpa only [rowsResult, hp] using UnaryHeaderCheck.result_keepsFrames false (12 * (n + 2)) gap 0 n input [] older
  | some parsed =>
      obtain ⟨count, body⟩ := parsed
      simp only [rowsResult, hp]
      split
      · exact TransitionRows.result_keepsFrames _ _ _ _ _ _ _
      · exact UnaryHeaderCheck.result_keepsFrames _ _ _ _ _ _ _ _

theorem tailResult_keepsFrames (n gap : Nat) (input : BitString) (older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (tailResult n gap input older) := by
  cases hp : PrefixCode.parseNat input with
  | none => simpa only [tailResult, hp] using UnaryHeaderCheck.result_keepsFrames true (12 * (n + 2)) gap 0 n input [] older
  | some parsed =>
      obtain ⟨start, table⟩ := parsed
      simp only [tailResult, hp]
      split
      · exact rowsResult_keepsFrames _ _ _ _
      · exact UnaryHeaderCheck.result_keepsFrames _ _ _ _ _ _ _ _

theorem result_keepsFrames (input : BitString) (older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (resultTape input older) := by
  cases hp : PrefixCode.parseNat input with
  | none => exact ⟨List.replicate input.length .one, [], by simp [resultTape, hp, StateBound.rejectTape, SegmentScan.fromRight], by simp [resultTape, hp, StateBound.rejectTape, SegmentScan.fromRight]⟩
  | some parsed => obtain ⟨n, rest⟩ := parsed; simpa only [resultTape, hp] using tailResult_keepsFrames n 0 rest older

theorem raw_preserves_source (input : BitString) :
    ∃ k before, k ≤ Polynomial.eval timePolynomial input.length ∧
      (steps rawMachine (initConfig rawMachine input) k).IsHalted ∧
      (steps rawMachine (initConfig rawMachine input) k).tape.left =
        before ++ .mark :: ((input.map bitToSymbol).reverse ++ [.mark]) := by
  obtain ⟨k, hk, ht⟩ := raw_polynomial_run input
  obtain ⟨before, _, hf, _⟩ := result_keepsFrames input (InputStateBound.sourceFrame input)
  refine ⟨k, before, hk, ?_, ?_⟩
  · rw [ht]; exact ⟨_, rfl⟩
  · simpa only [ht, InputStateBound.sourceFrame] using hf

theorem accepts_iff (input : BitString) :
    (∃ k, (steps rawMachine (initConfig rawMachine input) k).state = .halted .accept) ↔ (parseMachine input).isSome = true := by
  obtain ⟨k, _, ht⟩ := raw_run input
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : (parseMachine input).isSome = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

theorem parse_headers (input suffix : BitString) (M : Σ n, EffNTM n)
    (hp : parseMachine input = some (M, suffix)) :
    ∃ n start rest table body, ∃ rows : List (Row n),
      PrefixCode.parseNat input = some (n, rest) ∧
      PrefixCode.parseNat rest = some (start, table) ∧ start < n ∧
      PrefixCode.parseNat table = some (n, body) ∧
      PrefixCode.parseItems (rowCode n) n body = some (rows, suffix) := by
  obtain ⟨⟨n, rest⟩, hn, ht⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨⟨start, table⟩, hs, ht⟩ := Option.bind_eq_some_iff.mp ht
  dsimp only at ht
  split at ht
  next hstart =>
    obtain ⟨⟨rows, tail⟩, hr, ht⟩ := Option.bind_eq_some_iff.mp ht
    dsimp only at ht
    split at ht
    next hlen =>
      cases Option.some.inj ht
      obtain ⟨body, hc, hb, _⟩ := PrefixCode.list_parse_header (rowCode n) hr
      rw [hlen] at hc hb
      exact ⟨n, start, rest, table, body, rows, hn, hs, hstart, hc, hb⟩
    next => contradiction
  next => contradiction

theorem result_after_headers (n start : Nat) (input rest table body : BitString) (older : List Symbol)
    (hn : PrefixCode.parseNat input = some (n, rest)) (hs : PrefixCode.parseNat rest = some (start, table))
    (hstart : start < n) (hc : PrefixCode.parseNat table = some (n, body)) :
    resultTape input older = TransitionRows.resultTape n 0 n (start + n + 2) body [] older := by
  simp only [resultTape, hn, tailResult, hs, hstart, ↓reduceIte, rowsResult, hc, Nat.zero_add]
  rw [show start + 1 + n + 1 = start + n + 2 by omega]

theorem result_output (input suffix : BitString) (M : Σ n, EffNTM n) (older : List Symbol)
    (hp : parseMachine input = some (M, suffix)) : readOutput (resultTape input older) = some suffix := by
  obtain ⟨n, start, rest, table, body, rows, hn, hs, hstart, hc, hr⟩ := parse_headers input suffix M hp
  rw [result_after_headers n start input rest table body older hn hs hstart hc,
    TransitionRows.result_success n 0 n (start + n + 2) body suffix rows [] older hr]
  exact TransitionRows.parsedTape_output _ _ _ _ _ _ _

theorem parsed_raw_run (input suffix : BitString) (M : Σ n, EffNTM n)
    (hp : parseMachine input = some (M, suffix)) :
    ∃ k, k ≤ Polynomial.eval timePolynomial input.length ∧
      (steps rawMachine (initConfig rawMachine input) k).state = .halted .accept ∧
      readOutput (steps rawMachine (initConfig rawMachine input) k).tape = some suffix := by
  obtain ⟨k, hk, ht⟩ := raw_polynomial_run input
  refine ⟨k, hk, ?_, ?_⟩
  · simpa only [hp, Option.isSome_some, ↓reduceIte] using congrArg Config.state ht
  · rw [ht]; exact result_output input suffix M (InputStateBound.sourceFrame input) hp

theorem raw_result_span (input suffix : BitString) (M : Σ n, EffNTM n)
    (hp : parseMachine input = some (M, suffix)) :
    tapeSpan (resultTape input (InputStateBound.sourceFrame input)) ≤ 64 * (input.length + 5) * (input.length + 5) := by
  obtain ⟨n, start, rest, table, body, rows, hn, hs, hstart, hc, hr⟩ := parse_headers input suffix M hp
  rw [result_after_headers n start input rest table body _ hn hs hstart hc]
  have ht := TransitionRows.result_span_bound n 0 n (start + n + 2) body suffix rows [] (InputStateBound.sourceFrame input) hr
  have h1 := congrArg List.length (PrefixCode.parseNat_reconstruct input n rest hn)
  have h2 := congrArg List.length (PrefixCode.parseNat_reconstruct rest start table hs)
  have h3 := congrArg List.length (PrefixCode.parseNat_reconstruct table n body hc)
  simp only [List.length_append, PrefixCode.encodeNat_length] at h1 h2 h3
  have hsize : TransitionRows.inputSize n 0 n (start + n + 2) body [] = size n 0 rest := by
    unfold TransitionRows.inputSize size; simp only [List.length_nil]; omega
  rw [hsize] at ht
  have hraw := size_raw input rest n hn
  have hmaster : (InputStateBound.sourceFrame input).length = input.length + 1 := by
    simp [InputStateBound.sourceFrame]
  rw [hmaster] at ht
  have hprod := Nat.mul_le_mul (show n ≤ input.length + 5 by omega)
    (show 4 * (12 * (n + 2) + 2) ≤ 48 * (input.length + 5) by omega)
  have heq : (input.length + 5) * (48 * (input.length + 5)) = 48 * ((input.length + 5) * (input.length + 5)) := by ac_rfl
  rw [heq] at hprod
  have hsq := Nat.mul_le_mul_right (input.length + 5) (show 15 ≤ 3 * (input.length + 5) by omega)
  simp only [Nat.mul_assoc] at hsq ⊢
  omega

end PNP.Complexity.MachineDescriptionCheck
