import PNP.TM.UnaryLookupFrames
import PNP.TM.BoundedComposition

/-!
# Validate a unary field against a reusable bound

Layout: `mark | used zeros | remaining bound ones | gap blanks | mark | input`.
The head starts on the bound. Each input one and its required terminating zero
spend one bound cell, so acceptance is strict: value < original bound.

On success the routine erases the field, advances the cursor to its terminator,
restores every bound cell to one, and returns to the bound's start. Subsequent
checks can reuse the same counter. Missing terminators and exhausted bounds
reject, preserving both external frames. Supplying the bound remains an
explicit preparation obligation.
-/

namespace PNP.TM.BoundedUnary

open PNP.Strings SegmentScan

def machine : TM 5 where
  start := 0
  transition := fun q s =>
    match q.val, s with
    | 0, .zero => ⟨.running 0, .zero, .right⟩
    | 0, .one => ⟨.running 1, .zero, .right⟩
    | 1, .mark => ⟨.running 2, .blank, .right⟩
    | 1, s => ⟨.running 1, s, .right⟩
    | 2, .one => ⟨.running 3, .mark, .left⟩
    | 2, .zero => ⟨.running 4, .mark, .left⟩
    | 3, .mark => ⟨.running 0, .mark, .right⟩
    | 3, s => ⟨.running 3, s, .left⟩
    | 4, .mark => ⟨.halted .accept, .mark, .right⟩
    | 4, .zero => ⟨.running 4, .one, .left⟩
    | 4, s => ⟨.running 4, s, .left⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def layout (used remaining gap : Nat) (input leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame) (List.replicate used .zero ++ List.replicate remaining .one ++
    List.replicate gap .blank ++ .mark :: input)

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem count_zeros (used : Nat) (left rest : List Symbol) :
    steps machine ⟨.running 0, fromRight left (List.replicate used .zero ++ rest)⟩ used =
      ⟨.running 0, fromRight (List.replicate used .zero ++ left) rest⟩ := by
  simpa using scan_right machine 0 id (List.replicate used .zero) left rest (by
    intro s hs
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    rfl)

private theorem seek_right (word left rest : List Symbol)
    (hword : ∀ s ∈ word, s ≠ .mark) :
    steps machine ⟨.running 1, fromRight left (word ++ rest)⟩ word.length =
      ⟨.running 1, fromRight (word.reverse ++ left) rest⟩ := by
  simpa using scan_right machine 1 id word left rest (by
    intro s hs
    have hm := hword s hs
    cases s <;> simp_all [machine])

/-- Spend a bound cell and reach the next input cell. -/
theorem spend (used remaining gap : Nat) (input leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout used (remaining + 1) gap input leftFrame⟩
      (used + remaining + gap + 2) =
      ⟨.running 2, fromRight
        (.blank :: ((List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank).reverse ++
          List.replicate (used + 1) .zero ++ .mark :: leftFrame)) input⟩ := by
  let word := List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank
  have h0 := count_zeros used (.mark :: leftFrame)
    (List.replicate (remaining + 1) .one ++ (List.replicate gap .blank ++ .mark :: input))
  have h1 := step_right machine 0 .one .zero (.running 1)
    (List.replicate used .zero ++ .mark :: leftFrame) (word ++ .mark :: input) rfl
  have hseek := seek_right word (List.replicate (used + 1) .zero ++ .mark :: leftFrame)
    (.mark :: input) (by intro s hs hm; subst s; simp [word] at hs)
  have hmark := step_right machine 1 .mark .blank (.running 2)
    (word.reverse ++ List.replicate (used + 1) .zero ++ .mark :: leftFrame) input rfl
  have hfirst : steps machine
      ⟨.running 0, layout used (remaining + 1) gap input leftFrame⟩ (used + 1) =
      ⟨.running 1, fromRight (List.replicate (used + 1) .zero ++ .mark :: leftFrame)
        (word ++ .mark :: input)⟩ := by
    simp only [layout, List.append_assoc]
    apply chain h0 (k := 1)
    simpa [word, List.replicate_succ, List.append_assoc] using h1
  have htotal := chain (chain hfirst hseek) (k := 1) (by simpa only [List.append_assoc] using hmark)
  simpa [word, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htotal

/-- Consume one input one, leaving the bound partly crossed off. -/
theorem consume_one (used remaining gap : Nat) (rest leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout used (remaining + 1) gap (.one :: rest) leftFrame⟩
      (2 * (used + remaining + gap + 3)) =
      ⟨.running machine.start, layout (used + 1) remaining (gap + 1) rest leftFrame⟩ := by
  let word := Symbol.blank ::
    ((List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank).reverse ++
      List.replicate (used + 1) .zero)
  have hspend := spend used remaining gap (.one :: rest) leftFrame
  have hone := step_left machine 2 .one .mark (.running 3) (word ++ .mark :: leftFrame) rest rfl
  have hback := scan_left machine 3 id word (.mark :: leftFrame) (.mark :: rest) (by
    intro s hs
    have hm : s ≠ .mark := by intro hm; subst s; simp [word] at hs
    cases s <;> simp_all [machine])
  simp only [List.map_id] at hback
  have hhome := step_right machine 3 .mark .mark (.running 0) leftFrame
    (word.reverse ++ .mark :: rest) rfl
  have hmid : steps machine
      ⟨.running machine.start, layout used (remaining + 1) gap (.one :: rest) leftFrame⟩
      (used + remaining + gap + 2 + 1) =
      ⟨.running 3, fromLeft (word ++ .mark :: leftFrame) (.mark :: rest)⟩ := by
    apply chain hspend (k := 1)
    simpa only [word, List.cons_append, List.append_assoc] using hone
  have htotal := chain hmid (chain (k := 1) hback hhome)
  have htime : used + remaining + gap + 2 + 1 + (word.length + 1) =
      2 * (used + remaining + gap + 3) := by simp [word]; omega
  rw [htime] at htotal
  have hgap : List.replicate gap Symbol.blank ++ [.blank] = List.replicate (gap + 1) .blank := by
    rw [List.replicate_succ']
  simpa [layout, word, List.reverse_append, List.append_assoc, hgap] using htotal

/-- Consume the terminating zero, restore the complete bound, and return to
    the start. The new gap is exactly one cell longer. -/
theorem finish_zero (used remaining gap : Nat) (rest leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout used (remaining + 1) gap (.zero :: rest) leftFrame⟩
      (2 * (used + remaining + gap + 3)) =
      ⟨.halted .accept, layout 0 (used + remaining + 1) (gap + 1) rest leftFrame⟩ := by
  let word := Symbol.blank ::
    ((List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank).reverse ++
      List.replicate (used + 1) .zero)
  let restore : Symbol → Symbol := fun s => if s = .zero then .one else s
  have hspend := spend used remaining gap (.zero :: rest) leftFrame
  have hzero := step_left machine 2 .zero .mark (.running 4) (word ++ .mark :: leftFrame) rest rfl
  have hback := scan_left machine 4 restore word (.mark :: leftFrame) (.mark :: rest) (by
    intro s hs
    have hm : s ≠ .mark := by intro hm; subst s; simp [word] at hs
    cases s <;> simp_all [machine, restore])
  have hhome := step_right machine 4 .mark .mark (.halted .accept) leftFrame
    ((word.map restore).reverse ++ .mark :: rest) rfl
  have hmid : steps machine
      ⟨.running machine.start, layout used (remaining + 1) gap (.zero :: rest) leftFrame⟩
      (used + remaining + gap + 2 + 1) =
      ⟨.running 4, fromLeft (word ++ .mark :: leftFrame) (.mark :: rest)⟩ := by
    apply chain hspend (k := 1)
    simpa only [word, List.cons_append, List.append_assoc] using hzero
  have htotal := chain hmid (chain (k := 1) hback hhome)
  have htime : used + remaining + gap + 2 + 1 + (word.length + 1) =
      2 * (used + remaining + gap + 3) := by simp [word]; omega
  rw [htime] at htotal
  have hgap : List.replicate gap Symbol.blank ++ [.blank] = List.replicate (gap + 1) .blank := by
    rw [List.replicate_succ']
  simpa [layout, word, restore, List.reverse_append, List.map_append, List.map_reverse,
    List.append_assoc, hgap, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htotal

def exhaustedTape (used gap : Nat) (input leftFrame : List Symbol) : Tape :=
  fromRight (List.replicate used .zero ++ .mark :: leftFrame) (List.replicate gap .blank ++ .mark :: input)

theorem exhausted (used gap : Nat) (input leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout used 0 gap input leftFrame⟩ (used + 1) =
      ⟨.halted .reject, exhaustedTape used gap input leftFrame⟩ := by
  simp only [layout, List.replicate_zero, List.append_nil, List.append_assoc]
  apply chain (count_zeros used (.mark :: leftFrame) (List.replicate gap Symbol.blank ++ .mark :: input)) (k := 1)
  cases gap <;> rfl

def missingTape (used remaining gap : Nat) (rightFrame leftFrame : List Symbol) : Tape :=
  fromRight (.blank :: ((List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank).reverse ++
    List.replicate (used + 1) .zero ++ .mark :: leftFrame)) (.blank :: rightFrame)

theorem missing (used remaining gap : Nat) (rightFrame leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout used (remaining + 1) gap (.blank :: rightFrame) leftFrame⟩
      (used + remaining + gap + 3) =
      ⟨.halted .reject, missingTape used remaining gap rightFrame leftFrame⟩ :=
  chain (spend used remaining gap (.blank :: rightFrame) leftFrame) (k := 1) rfl

/-- Executable specification: the terminator consumes one unit of the bound. -/
def check : Nat → BitString → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | _ + 1, false :: _ => true
  | bound + 1, true :: rest => check bound rest

theorem check_eq_parse (bound : Nat) (input : BitString) :
    check bound input = (match PrefixCode.parseNat input with
      | none => false
      | some (value, _) => decide (value < bound)) := by
  induction bound generalizing input with
  | zero => cases PrefixCode.parseNat input <;> simp [check]
  | succ bound ih =>
      cases input with
      | nil => rfl
      | cons bit rest =>
          cases bit with
          | false => rfl
          | true =>
              rw [check, ih]
              cases h : PrefixCode.parseNat rest with
              | none => simp [PrefixCode.parseNat, h]
              | some parsed => obtain ⟨value, suffix⟩ := parsed; simp [PrefixCode.parseNat, h]

def resultTape (used bound gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) : Tape :=
  match bound, input with
  | 0, _ => exhaustedTape used gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame
  | remaining + 1, [] => missingTape used remaining gap rightFrame leftFrame
  | remaining + 1, false :: rest => layout 0 (used + remaining + 1) (gap + 1)
      (rest.map bitToSymbol ++ .blank :: rightFrame) leftFrame
  | remaining + 1, true :: rest => resultTape (used + 1) remaining (gap + 1) rest leftFrame rightFrame

/-- Total bounded execution on arbitrary binary fields. -/
theorem check_run (used bound gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol)
    (budget : Nat) (hb : 2 * (used + bound + gap + input.length + 3) ≤ budget) :
    ∃ k, k ≤ (bound + 1) * budget ∧
      steps machine ⟨.running machine.start,
        layout used bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if check bound input then .accept else .reject), resultTape used bound gap input leftFrame rightFrame⟩ := by
  induction bound generalizing used gap input with
  | zero => exact ⟨used + 1, by simpa using (show used + 1 ≤ budget by omega),
      exhausted used gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩
  | succ remaining ih =>
      have hmul := Nat.mul_le_mul_right budget (show 1 ≤ remaining + 1 + 1 by omega)
      simp only [Nat.one_mul] at hmul
      cases input with
      | nil => exact ⟨used + remaining + gap + 3, by omega, missing used remaining gap rightFrame leftFrame⟩
      | cons bit rest =>
          simp only [List.length_cons] at hb
          cases bit with
          | false => exact ⟨2 * (used + remaining + gap + 3), by omega,
              finish_zero used remaining gap (rest.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩
          | true =>
              obtain ⟨k, hk, ht⟩ := ih (used + 1) (gap + 1) rest (by omega)
              refine ⟨2 * (used + remaining + gap + 3) + k, ?_, ?_⟩
              · rw [Nat.add_mul, Nat.one_mul]
                omega
              · rw [steps_add]
                change steps machine (steps machine ⟨.running machine.start,
                  layout used (remaining + 1) gap (.one :: (rest.map bitToSymbol ++ .blank :: rightFrame)) leftFrame⟩
                  (2 * (used + remaining + gap + 3))) k = _
                rw [consume_one]
                exact ht

/-- Charge failure or success to the available input cells. This sharper
    accounting composes across a counted list without paying for the complete
    bound afresh for each item. -/
theorem check_run_by_input (used bound gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol)
    (budget : Nat) (hb : 2 * (used + bound + gap + input.length + 3) ≤ budget) :
    ∃ k, k ≤ (input.length + 1) * budget ∧
      steps machine ⟨.running machine.start,
        layout used bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if check bound input then .accept else .reject), resultTape used bound gap input leftFrame rightFrame⟩ := by
  induction bound generalizing used gap input with
  | zero =>
      have hm := Nat.mul_le_mul_right budget (show 1 ≤ input.length + 1 by omega)
      exact ⟨used + 1, by simpa using (show used + 1 ≤ (input.length + 1) * budget by omega),
        exhausted used gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩
  | succ remaining ih =>
      cases input with
      | nil => exact ⟨used + remaining + gap + 3, by simpa using (show used + remaining + gap + 3 ≤ budget by omega),
          missing used remaining gap rightFrame leftFrame⟩
      | cons bit rest =>
          simp only [List.length_cons] at hb ⊢
          have hm := Nat.mul_le_mul_right budget (show 1 ≤ rest.length + 1 + 1 by omega)
          simp only [Nat.one_mul] at hm
          cases bit with
          | false => exact ⟨2 * (used + remaining + gap + 3), by omega,
              finish_zero used remaining gap (rest.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩
          | true =>
              obtain ⟨k, hk, ht⟩ := ih (used + 1) (gap + 1) rest (by omega)
              refine ⟨2 * (used + remaining + gap + 3) + k, ?_, ?_⟩
              · rw [Nat.add_mul, Nat.one_mul]
                omega
              · rw [steps_add]
                change steps machine (steps machine ⟨.running machine.start,
                  layout used (remaining + 1) gap (.one :: (rest.map bitToSymbol ++ .blank :: rightFrame)) leftFrame⟩
                  (2 * (used + remaining + gap + 3))) k = _
                rw [consume_one]
                exact ht

/-- Successful calls are charged only for this field, including its terminator;
    the arbitrary following symbols do not enter this budget. -/
theorem encoded_run (used bound gap value : Nat) (suffix leftFrame : List Symbol)
    (hlt : value < bound) (budget : Nat)
    (hb : 2 * (used + bound + gap + value + 3) ≤ budget) :
    ∃ k, k ≤ (value + 1) * budget ∧
      steps machine ⟨.running machine.start,
        layout used bound gap ((PrefixCode.encodeNat value).map bitToSymbol ++ suffix) leftFrame⟩ k =
        ⟨.halted .accept, layout 0 (used + bound) (gap + value + 1) suffix leftFrame⟩ := by
  induction value generalizing used bound gap with
  | zero =>
      cases bound with
      | zero => omega
      | succ remaining =>
          refine ⟨2 * (used + remaining + gap + 3), by simpa using
            (show 2 * (used + remaining + gap + 3) ≤ budget by omega), ?_⟩
          simpa [PrefixCode.encodeNat, bitToSymbol, Nat.add_assoc] using finish_zero used remaining gap suffix leftFrame
  | succ value ih =>
      cases bound with
      | zero => omega
      | succ remaining =>
          obtain ⟨k, hk, ht⟩ := ih (used + 1) remaining (gap + 1) (by omega) (by omega)
          refine ⟨2 * (used + remaining + gap + 3) + k, ?_, ?_⟩
          · rw [Nat.add_mul, Nat.one_mul]
            omega
          · have hr := chain (consume_one used remaining gap
              ((PrefixCode.encodeNat value).map bitToSymbol ++ suffix) leftFrame) ht
            simpa [PrefixCode.encodeNat, List.replicate_succ, bitToSymbol,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem check_quadratic (bound gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * (bound + gap + input.length + 3) * (bound + gap + input.length + 3) ∧
      steps machine ⟨.running machine.start,
        layout 0 bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if check bound input then .accept else .reject), resultTape 0 bound gap input leftFrame rightFrame⟩ := by
  obtain ⟨k, hk, ht⟩ := check_run 0 bound gap input leftFrame rightFrame
    (2 * (bound + gap + input.length + 3)) (by simp)
  refine ⟨k, Nat.le_trans hk ?_, ht⟩
  rw [Nat.mul_comm (bound + 1)]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A valid field restores the bound and advances the cursor by its full
    encoded length. The same machine can check the next field immediately. -/
theorem resultTape_success (used bound gap value : Nat) (suffix : BitString)
    (leftFrame rightFrame : List Symbol) (hlt : value < bound) :
    resultTape used bound gap (PrefixCode.encodeNat value ++ suffix) leftFrame rightFrame =
      layout 0 (used + bound) (gap + value + 1) (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame := by
  induction value generalizing used bound gap with
  | zero => cases bound <;> simp_all [resultTape, PrefixCode.encodeNat, Nat.add_assoc]
  | succ value ih =>
      cases bound with
      | zero => omega
      | succ remaining =>
          change resultTape (used + 1) remaining (gap + 1) (PrefixCode.encodeNat value ++ suffix) leftFrame rightFrame = _
          have ht := ih (used + 1) remaining (gap + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

private theorem fromRight_keepsFrames (before active leftFrame rightFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame rightFrame
      (fromRight (before ++ .mark :: leftFrame) (active ++ .blank :: rightFrame)) := by
  refine ⟨before, active, ?_, ?_⟩ <;> cases active <;> rfl

theorem layout_keepsFrames (used bound gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame rightFrame
      (layout used bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame) := by
  have hf := fromRight_keepsFrames [] (List.replicate used .zero ++ List.replicate bound .one ++
    List.replicate gap .blank ++ .mark :: input.map bitToSymbol) leftFrame rightFrame
  simpa only [layout, List.nil_append, List.append_assoc, List.cons_append] using hf

theorem resultTape_keepsFrames (used bound gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame rightFrame (resultTape used bound gap input leftFrame rightFrame) := by
  induction bound generalizing used gap input with
  | zero =>
      have hf := fromRight_keepsFrames (List.replicate used .zero)
        (List.replicate gap .blank ++ .mark :: input.map bitToSymbol) leftFrame rightFrame
      simpa only [resultTape, exhaustedTape, List.append_assoc, List.cons_append] using hf
  | succ remaining ih =>
      cases input with
      | nil =>
          have hf := fromRight_keepsFrames (.blank ::
            ((List.replicate remaining Symbol.one ++ List.replicate gap Symbol.blank).reverse ++
              List.replicate (used + 1) .zero)) [] leftFrame rightFrame
          simpa only [resultTape, missingTape, List.append_assoc, List.cons_append, List.nil_append] using hf
      | cons bit rest =>
          cases bit with
          | false => exact layout_keepsFrames 0 (used + remaining + 1) (gap + 1) rest leftFrame rightFrame
          | true => exact ih (used + 1) (gap + 1) rest

theorem parsed_run (bound gap value : Nat) (input suffix : BitString) (leftFrame rightFrame : List Symbol)
    (hparse : PrefixCode.parseNat input = some (value, suffix)) (hlt : value < bound) :
    ∃ k, k ≤ 2 * (bound + gap + input.length + 3) * (bound + gap + input.length + 3) ∧
      steps machine ⟨.running machine.start,
        layout 0 bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted .accept, layout 0 bound (gap + value + 1) (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ := by
  obtain ⟨k, hk, ht⟩ := check_quadratic bound gap input leftFrame rightFrame
  have hout : resultTape 0 bound gap input leftFrame rightFrame =
      layout 0 bound (gap + value + 1) (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame := by
    rw [← PrefixCode.parseNat_reconstruct input value suffix hparse]
    simpa only [Nat.zero_add] using resultTape_success 0 bound gap value suffix leftFrame rightFrame hlt
  exact ⟨k, hk, by simpa [check_eq_parse, hparse, hlt, hout] using ht⟩

theorem accepts_iff (bound gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start,
      layout 0 bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k).state = .halted .accept) ↔
      check bound input = true := by
  obtain ⟨k, _, ht⟩ := check_quadratic bound gap input leftFrame rightFrame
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

def pairMachine : TM 10 := seq machine machine

/-- Consecutive field checks reuse the actual restored bound. The second
    check may reject; its increased gap is paid for by the consumed input. -/
theorem pair_run (bound gap value : Nat) (input suffix : BitString) (leftFrame rightFrame : List Symbol)
    (hparse : PrefixCode.parseNat input = some (value, suffix)) (hlt : value < bound) :
    ∃ k, k ≤ 4 * (bound + gap + input.length + 3) * (bound + gap + input.length + 3) ∧
      steps pairMachine ⟨.running pairMachine.start,
        layout 0 bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if check bound suffix then .accept else .reject),
          resultTape 0 bound (gap + value + 1) suffix leftFrame rightFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := parsed_run bound gap value input suffix leftFrame rightFrame hparse hlt
  obtain ⟨j, hj, hu⟩ := check_quadratic bound (gap + value + 1) suffix leftFrame rightFrame
  obtain ⟨k, hk, hrun⟩ := seq_bounded_runs machine machine
    (layout 0 bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame)
    (layout 0 bound (gap + value + 1) (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame)
    (resultTape 0 bound (gap + value + 1) suffix leftFrame rightFrame) i j
    (if check bound suffix then .accept else .reject) ht hu
  have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input value suffix hparse)
  simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
  have hsize : bound + (gap + value + 1) + suffix.length + 3 = bound + gap + input.length + 3 := by omega
  rw [hsize] at hj
  refine ⟨k, Nat.le_trans hk ?_, hrun⟩
  have hsum := Nat.add_le_add hi hj
  simpa only [← Nat.add_mul, show 2 + 2 = 4 from rfl] using hsum

end PNP.TM.BoundedUnary
