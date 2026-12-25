import PNP.Complexity.HeaderCounter

/-! Check a unary header against a remote counter. `strict = true` checks
value < remaining; `strict = false` checks equality. Both outcomes restore
the counter, so consecutive headers and the row loop share the same cells. -/

namespace PNP.Complexity.UnaryHeaderCheck

open PNP.Strings PNP.TM
open TransitionRowCounter (layout nextUsed outcome)

def counterEmbed (q : Fin 40) : Fin 48 := ⟨q.val, by omega⟩
def advanceEmbed (finish : Bool) (q : Fin 3) : Fin 48 :=
  ⟨42 + (if finish then 3 else 0) + q.val, by cases finish <;> simp <;> omega⟩

def counterResume : HaltState → MachineState 48
  | .accept => .running 40
  | .reject => .running 41

def advanceResume (finish : Bool) : HaltState → MachineState 48
  | .accept => if finish then .halted .accept else .running (counterEmbed TransitionRowCounter.machine.start)
  | .reject => .halted .reject

def inspectState (strict available : Bool) : Symbol → MachineState 48
  | .one => if available then .running (advanceEmbed false HeaderCounter.advance.start) else .halted .reject
  | .zero => if strict == available then .running (advanceEmbed true HeaderCounter.advance.start) else .halted .reject
  | _ => .halted .reject

def scanMachine (strict : Bool) : TM 48 where
  start := counterEmbed TransitionRowCounter.machine.start
  transition := fun q s =>
    if h : q.val < 40 then
      let tr := TransitionRowCounter.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState counterEmbed counterResume tr.nextState, tr.write, tr.move⟩
    else if q.val < 42 then
      ⟨inspectState strict (q.val == 40) s, s, .stay⟩
    else if h : q.val < 45 then
      let tr := HeaderCounter.advance.transition ⟨q.val - 42, by omega⟩ s
      ⟨Subroutine.mapState (advanceEmbed false) (advanceResume false) tr.nextState, tr.write, tr.move⟩
    else
      let tr := HeaderCounter.advance.transition ⟨q.val - 45, by omega⟩ s
      ⟨Subroutine.mapState (advanceEmbed true) (advanceResume true) tr.nextState, tr.write, tr.move⟩

theorem counter_transition (strict : Bool) (q : Fin 40) (s : Symbol) :
    (scanMachine strict).transition (counterEmbed q) s =
      ⟨Subroutine.mapState counterEmbed counterResume (TransitionRowCounter.machine.transition q s).nextState,
        (TransitionRowCounter.machine.transition q s).write, (TransitionRowCounter.machine.transition q s).move⟩ := by
  simp [scanMachine, counterEmbed, q.isLt]

theorem advance_transition (strict finish : Bool) (q : Fin 3) (s : Symbol) :
    (scanMachine strict).transition (advanceEmbed finish q) s =
      ⟨Subroutine.mapState (advanceEmbed finish) (advanceResume finish) (HeaderCounter.advance.transition q s).nextState,
        (HeaderCounter.advance.transition q s).write, (HeaderCounter.advance.transition q s).move⟩ := by
  cases finish <;> simp [scanMachine, advanceEmbed, show ¬ 42 + q.val < 40 by omega,
    show ¬ 42 + q.val < 42 by omega, show 42 + q.val < 45 by omega,
    show ¬ 45 + q.val < 40 by omega, show ¬ 45 + q.val < 42 by omega,
    show ¬ 45 + q.val < 45 by omega]

structure ScanResult where
  accepted : Bool
  gap : Nat
  used : Nat
  remaining : Nat
  suffix : BitString

def scan (strict : Bool) (gap used remaining : Nat) : BitString → ScanResult
  | [] => ⟨false, gap, nextUsed used remaining, remaining - 1, []⟩
  | false :: rest =>
      if strict == decide (0 < remaining) then
        ⟨true, gap + 1, nextUsed used remaining, remaining - 1, rest⟩
      else ⟨false, gap, nextUsed used remaining, remaining - 1, false :: rest⟩
  | true :: rest => match remaining with
      | 0 => ⟨false, gap, used, 0, true :: rest⟩
      | remaining + 1 => scan strict (gap + 1) (used + 1) remaining rest

def ScanResult.tape (result : ScanResult) (bound : Nat) (word older : List Symbol) : Tape :=
  layout bound result.gap result.used result.remaining result.suffix word older

theorem scan_count (strict : Bool) (gap used remaining : Nat) (input : BitString) :
    (scan strict gap used remaining input).used + (scan strict gap used remaining input).remaining = used + remaining := by
  induction input generalizing gap used remaining with
  | nil => simpa only [scan] using TransitionRowCounter.count_conserved used remaining
  | cons bit rest ih =>
      cases bit with
      | false => simp only [scan]; split <;> exact TransitionRowCounter.count_conserved used remaining
      | true => cases remaining with
          | zero => rfl
          | succ remaining => simpa only [scan, Nat.add_assoc, Nat.add_comm 1] using ih (gap + 1) (used + 1) remaining

theorem scan_span (strict : Bool) (gap used remaining : Nat) (input : BitString) :
    (scan strict gap used remaining input).gap + (scan strict gap used remaining input).suffix.length ≤ gap + input.length := by
  induction input generalizing gap used remaining with
  | nil => simp [scan]
  | cons bit rest ih =>
      cases bit with
      | false => simp only [scan]; split <;> simp <;> omega
      | true => cases remaining with
          | zero => simp [scan]
          | succ remaining => have h := ih (gap + 1) (used + 1) remaining; simp only [scan, List.length_cons]; omega

def check (strict : Bool) (remaining : Nat) (input : BitString) : Bool :=
  match PrefixCode.parseNat input with
  | none => false
  | some (value, _) => if strict then decide (value < remaining) else decide (value = remaining)

theorem check_iff (strict : Bool) (remaining : Nat) (input : BitString) :
    check strict remaining input = true ↔ ∃ value suffix,
      PrefixCode.parseNat input = some (value, suffix) ∧ (if strict then value < remaining else value = remaining) := by
  cases hp : PrefixCode.parseNat input with
  | none => simp [check, hp]
  | some parsed => obtain ⟨value, suffix⟩ := parsed; cases strict <;> simp [check, hp]

theorem scan_check (strict : Bool) (gap used remaining : Nat) (input : BitString) :
    (scan strict gap used remaining input).accepted = check strict remaining input := by
  induction input generalizing gap used remaining with
  | nil => simp [scan, check, PrefixCode.parseNat]
  | cons bit rest ih =>
      cases bit with
      | false => cases strict <;> cases remaining <;> simp [scan, check, PrefixCode.parseNat]
      | true =>
          cases remaining with
          | zero => cases hp : PrefixCode.parseNat rest <;> simp [scan, check, PrefixCode.parseNat, hp]
          | succ remaining =>
              rw [scan, ih]
              cases hp : PrefixCode.parseNat rest with
              | none => simp [check, PrefixCode.parseNat, hp]
              | some parsed => obtain ⟨value, suffix⟩ := parsed; cases strict <;> simp [check, PrefixCode.parseNat, hp]

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

def headSymbol : BitString → Symbol
  | [] => .blank
  | bit :: _ => bitToSymbol bit

theorem inspect_exact (strict : Bool) (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol) :
    steps (scanMachine strict)
      ⟨counterResume (outcome remaining), layout bound gap (nextUsed used remaining) (remaining - 1) input word older⟩ 1 =
      ⟨inspectState strict (decide (0 < remaining)) (headSymbol input),
        layout bound gap (nextUsed used remaining) (remaining - 1) input word older⟩ := by
  cases remaining <;> cases input with
    | nil => rfl
    | cons bit rest => cases bit <;> rfl

theorem advance_run (strict finish : Bool) (bound gap used remaining : Nat) (bit : Bool)
    (suffix : BitString) (word older : List Symbol) :
    ∃ k, k ≤ 3 ∧ steps (scanMachine strict)
      ⟨.running (advanceEmbed finish HeaderCounter.advance.start), layout bound gap used remaining (bit :: suffix) word older⟩ k =
      ⟨advanceResume finish .accept, layout bound (gap + 1) used remaining suffix word older⟩ :=
  Subroutine.bounded_run HeaderCounter.advance (scanMachine strict) (advanceEmbed finish) (advanceResume finish)
    (advance_transition strict finish) _ _ 3 .accept (HeaderCounter.advance_exact bound gap used remaining bit suffix word older)

theorem scan_run_capped (strict : Bool) (bound gap used remaining : Nat) (input : BitString)
    (word older : List Symbol) (cap : Nat) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word)
    (hc : gap + used + 2 * input.length ≤ cap) :
    ∃ k, k ≤ (input.length + 1) * (2 * (bound + word.length + cap) + 39) ∧
      steps (scanMachine strict) ⟨.running (scanMachine strict).start, layout bound gap used remaining input word older⟩ k =
        ⟨.halted (if (scan strict gap used remaining input).accepted then .accept else .reject),
          (scan strict gap used remaining input).tape bound word older⟩ := by
  induction input generalizing gap used remaining with
  | nil =>
      obtain ⟨i, hi, ht⟩ := TransitionRowCounter.run bound gap used remaining [] word older hb hw
      obtain ⟨a, ha, hu⟩ := Subroutine.bounded_run TransitionRowCounter.machine (scanMachine strict)
        counterEmbed counterResume (counter_transition strict) _ _ i (outcome remaining) ht
      have hv := chain hu (inspect_exact strict bound gap used remaining [] word older)
      exact ⟨a + 1, by simp only [List.length_nil, Nat.zero_add, Nat.one_mul] at hc ⊢; omega,
        by simpa only [scan, ScanResult.tape, headSymbol, inspectState, Bool.false_eq_true, ↓reduceIte] using hv⟩
  | cons bit rest ih =>
      obtain ⟨i, hi, ht⟩ := TransitionRowCounter.run bound gap used remaining (bit :: rest) word older hb hw
      obtain ⟨a, ha, hu⟩ := Subroutine.bounded_run TransitionRowCounter.machine (scanMachine strict)
        counterEmbed counterResume (counter_transition strict) _ _ i (outcome remaining) ht
      have hv := chain hu (inspect_exact strict bound gap used remaining (bit :: rest) word older)
      have hbase : a + 1 + 3 ≤ 2 * (bound + word.length + cap) + 39 := by simp only [List.length_cons] at hc; omega
      have hmult := Nat.mul_le_mul_right (2 * (bound + word.length + cap) + 39)
        (show 1 ≤ (bit :: rest).length + 1 by simp)
      simp only [Nat.one_mul] at hmult
      cases bit with
      | false =>
          by_cases h : (strict == decide (0 < remaining)) = true
          · obtain ⟨b, hb', hz⟩ := advance_run strict true bound gap (nextUsed used remaining) (remaining - 1) false rest word older
            have hv' : steps (scanMachine strict)
                ⟨.running (scanMachine strict).start, layout bound gap used remaining (false :: rest) word older⟩ (a + 1) =
                ⟨.running (advanceEmbed true HeaderCounter.advance.start),
                  layout bound gap (nextUsed used remaining) (remaining - 1) (false :: rest) word older⟩ := by
              simpa only [headSymbol, bitToSymbol, inspectState, h, ↓reduceIte] using hv
            refine ⟨a + 1 + b, by omega, ?_⟩
            simpa only [scan, h, ↓reduceIte, ScanResult.tape, advanceResume] using chain hv' hz
          · exact ⟨a + 1, by omega, by simpa only
              [scan, h, ↓reduceIte, ScanResult.tape, headSymbol, bitToSymbol, inspectState] using hv⟩
      | true =>
          cases remaining with
          | zero => exact ⟨a + 1, by omega, hv⟩
          | succ remaining =>
              obtain ⟨b, hb', hz⟩ := advance_run strict false bound gap (used + 1) remaining true rest word older
              have hv' : steps (scanMachine strict)
                  ⟨.running (scanMachine strict).start, layout bound gap used (remaining + 1) (true :: rest) word older⟩ (a + 1) =
                  ⟨.running (advanceEmbed false HeaderCounter.advance.start),
                    layout bound gap (used + 1) remaining (true :: rest) word older⟩ := by
                simpa only [headSymbol, bitToSymbol, inspectState, Nat.zero_lt_succ, decide_true,
                  ↓reduceIte, nextUsed, Nat.add_sub_cancel] using hv
              obtain ⟨c, hcc, hrun⟩ := ih (gap + 1) (used + 1) remaining (by simp only [List.length_cons] at hc; omega)
              have hab : steps (scanMachine strict)
                  ⟨.running (scanMachine strict).start, layout bound gap used (remaining + 1) (true :: rest) word older⟩ (a + 1 + b) =
                  ⟨.running (scanMachine strict).start, layout bound (gap + 1) (used + 1) remaining rest word older⟩ :=
                chain hv' hz
              refine ⟨a + 1 + b + c, ?_, chain hab hrun⟩
              simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hcc ⊢
              omega

def machine (strict : Bool) : TM 106 := AfterExit.machine (scanMachine strict) HeaderCounter.restore

def resultTape (strict : Bool) (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol) : Tape :=
  layout bound (scan strict gap used remaining input).gap 0 (used + remaining)
    (scan strict gap used remaining input).suffix word older

theorem run_bound (strict : Bool) (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ (input.length + 1) * (2 * (bound + word.length + (gap + used + 2 * input.length)) + 39) +
        2 * (bound + gap + input.length + word.length + used + remaining) + 35 ∧
      steps (machine strict) ⟨.running (machine strict).start, layout bound gap used remaining input word older⟩ k =
        ⟨.halted (if check strict remaining input then .accept else .reject), resultTape strict bound gap used remaining input word older⟩ := by
  obtain ⟨i, hi, ht⟩ := scan_run_capped strict bound gap used remaining input word older
    (gap + used + 2 * input.length) hb hw (by omega)
  obtain ⟨j, hj, hu⟩ := HeaderCounter.restore_run bound (scan strict gap used remaining input).gap
    (scan strict gap used remaining input).used (scan strict gap used remaining input).remaining
    (scan strict gap used remaining input).suffix word older hb hw
  obtain ⟨k, hk, hv⟩ := AfterExit.run (scanMachine strict) HeaderCounter.restore _ _ _ i j
    (if (scan strict gap used remaining input).accepted then .accept else .reject) ht hu
  have hc := scan_count strict gap used remaining input
  have hs := scan_span strict gap used remaining input
  refine ⟨k, by omega, ?_⟩
  simpa only [scan_check, hc, resultTape] using hv

def inputSize (bound gap used remaining : Nat) (input : BitString) (word : List Symbol) : Nat :=
  bound + gap + used + remaining + input.length + word.length + 5

theorem run (strict : Bool) (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ 10 * inputSize bound gap used remaining input word * inputSize bound gap used remaining input word ∧
      steps (machine strict) ⟨.running (machine strict).start, layout bound gap used remaining input word older⟩ k =
        ⟨.halted (if check strict remaining input then .accept else .reject), resultTape strict bound gap used remaining input word older⟩ := by
  obtain ⟨k, hk, ht⟩ := run_bound strict bound gap used remaining input word older hb hw
  let size := inputSize bound gap used remaining input word
  have hs : 10 ≤ size := by unfold size inputSize; omega
  have hm := Nat.mul_le_mul (show input.length + 1 ≤ size by unfold size inputSize; omega)
    (show 2 * (bound + word.length + (gap + used + 2 * input.length)) + 39 ≤ 8 * size by unfold size inputSize; omega)
  have hl : 2 * (bound + gap + input.length + word.length + used + remaining) + 35 ≤ 5 * size := by
    unfold size inputSize; omega
  have hsq := Nat.mul_le_mul_left size (show 5 ≤ size by omega)
  have heq : size * (8 * size) = 8 * (size * size) := by simp only [Nat.mul_left_comm]
  rw [heq] at hm
  refine ⟨k, ?_, ht⟩
  change k ≤ 10 * size * size
  simp only [Nat.mul_assoc]
  rw [Nat.mul_comm size 5] at hsq
  omega

theorem scan_encode_success (strict : Bool) (gap used remaining value : Nat) (suffix : BitString)
    (h : if strict then value < remaining else value = remaining) :
    (scan strict gap used remaining (PrefixCode.encodeNat value ++ suffix)).gap = gap + value + 1 ∧
    (scan strict gap used remaining (PrefixCode.encodeNat value ++ suffix)).suffix = suffix := by
  induction value generalizing gap used remaining with
  | zero => cases strict <;> cases remaining <;> simp_all [PrefixCode.encodeNat, scan]
  | succ value ih =>
      cases remaining with
      | zero => cases strict <;> simp_all
      | succ remaining =>
          have hh : if strict then value < remaining else value = remaining := by cases strict <;> simp_all
          have ht := ih (gap + 1) (used + 1) remaining hh
          simpa [PrefixCode.encodeNat, List.replicate_succ, scan, Nat.add_assoc, Nat.add_left_comm] using ht

theorem result_success (strict : Bool) (bound gap used remaining value : Nat) (input suffix : BitString)
    (word older : List Symbol) (hp : PrefixCode.parseNat input = some (value, suffix))
    (h : if strict then value < remaining else value = remaining) :
    resultTape strict bound gap used remaining input word older = layout bound (gap + value + 1) 0 (used + remaining) suffix word older := by
  rw [← PrefixCode.parseNat_reconstruct input value suffix hp]
  obtain ⟨hg, hs⟩ := scan_encode_success strict gap used remaining value suffix h
  simp only [resultTape, hg, hs]

theorem parsed_run (strict : Bool) (bound gap used remaining value : Nat) (input suffix : BitString)
    (word older : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word)
    (hp : PrefixCode.parseNat input = some (value, suffix))
    (h : if strict then value < remaining else value = remaining) :
    ∃ k, k ≤ 10 * inputSize bound gap used remaining input word * inputSize bound gap used remaining input word ∧
      steps (machine strict) ⟨.running (machine strict).start, layout bound gap used remaining input word older⟩ k =
        ⟨.halted .accept, layout bound (gap + value + 1) 0 (used + remaining) suffix word older⟩ := by
  obtain ⟨k, hk, ht⟩ := run strict bound gap used remaining input word older hb hw
  have hc : check strict remaining input = true := by cases strict <;> simp_all [check]
  refine ⟨k, hk, ?_⟩
  simpa only [hc, ↓reduceIte,
    result_success strict bound gap used remaining value input suffix word older hp h] using ht

theorem result_keepsFrames (strict : Bool) (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (resultTape strict bound gap used remaining input word older) :=
  TransitionRowCounter.layout_keepsFrames _ _ _ _ _ _ _

theorem accepts_iff (strict : Bool) (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol)
    (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    (∃ k, (steps (machine strict) ⟨.running (machine strict).start,
      layout bound gap used remaining input word older⟩ k).state = .halted .accept) ↔ check strict remaining input = true := by
  obtain ⟨k, _, ht⟩ := run strict bound gap used remaining input word older hb hw
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : check strict remaining input = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

end PNP.Complexity.UnaryHeaderCheck
