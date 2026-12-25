import PNP.TM.BoundedUnary
import PNP.TM.Subroutine

/-!
# Counted traversal with semantic field validation

Layout: `mark | used item zeros | remaining item ones | mark |
bound ones | gap blanks | mark | payload`. Both counters are tape data.
The eleven-state machine checks exactly the declared number of unary fields,
requires each value to be strictly below the bound, and reuses the restored
bound after every successful check. Rejection by the subroutine is rejection
by the whole controller. Success leaves the unconsumed suffix under the head.

The layout is a prepared-call interface: constructing the two counters from
raw headers, and arranging the next semantic list, are separate obligations.
-/

namespace PNP.TM.ValidatedFields

open PNP.Strings SegmentScan

def embed (q : Fin 5) : Fin 11 := ⟨q.val, by omega⟩

def resume : HaltState → MachineState 11
  | .accept => .running 7
  | .reject => .halted .reject

def machine : TM 11 where
  start := 5
  transition := fun q s =>
    if h : q.val < 5 then
      let tr := BoundedUnary.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
    | 5, .zero => ⟨.running 5, .zero, .right⟩
    | 5, .one => ⟨.running 6, .zero, .right⟩
    | 5, .mark => ⟨.running 9, .mark, .right⟩
    | 6, .one => ⟨.running 6, .one, .right⟩
    | 6, .mark => ⟨.running 0, .mark, .right⟩
    | 7, s => ⟨.running 8, s, .left⟩
    | 8, .mark => ⟨.running 10, .mark, .left⟩
    | 9, .one => ⟨.running 9, .one, .right⟩
    | 9, .blank => ⟨.running 9, .blank, .right⟩
    | 9, .mark => ⟨.halted .accept, .mark, .right⟩
    | 10, .zero => ⟨.running 10, .zero, .left⟩
    | 10, .one => ⟨.running 10, .one, .left⟩
    | 10, .mark => ⟨.running 5, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (q : Fin 5) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (BoundedUnary.machine.transition q s).nextState,
        (BoundedUnary.machine.transition q s).write, (BoundedUnary.machine.transition q s).move⟩ := by
  simp [machine, embed, q.isLt]

def layout (used count bound gap : Nat) (input leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: leftFrame) (List.replicate used .zero ++ List.replicate count .one ++
    .mark :: (List.replicate bound .one ++ List.replicate gap .blank ++ .mark :: input))

/-- The item counter lies behind the validator's protected left anchor. -/
def innerFrame (used count : Nat) (leftFrame : List Symbol) : List Symbol :=
  List.replicate count .one ++ List.replicate used .zero ++ .mark :: leftFrame

def exitFrame (used bound gap : Nat) (leftFrame : List Symbol) : List Symbol :=
  List.replicate gap .blank ++ List.replicate bound .one ++
    .mark :: (List.replicate used .zero ++ .mark :: leftFrame)

def exitTape (used bound gap : Nat) (input leftFrame : List Symbol) : Tape :=
  fromRight (.mark :: exitFrame used bound gap leftFrame) input

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

/-- Spend one item and enter the validator without disturbing its bound. -/
theorem enter (used count bound gap : Nat) (input leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout used (count + 1) bound gap input leftFrame⟩
      (used + count + 2) =
      ⟨.running (embed BoundedUnary.machine.start),
        BoundedUnary.layout 0 bound gap input (innerFrame (used + 1) count leftFrame)⟩ := by
  let tail := List.replicate bound Symbol.one ++ List.replicate gap .blank ++ .mark :: input
  have hz := scan_right machine 5 id (List.replicate used .zero) (.mark :: leftFrame)
    (List.replicate (count + 1) .one ++ .mark :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have ho := step_right machine 5 .one .zero (.running 6)
    (List.replicate used .zero ++ .mark :: leftFrame)
    (List.replicate count .one ++ .mark :: tail) rfl
  have hs := scan_right machine 6 id (List.replicate count .one)
    (List.replicate (used + 1) .zero ++ .mark :: leftFrame) (.mark :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hm := step_right machine 6 .mark .mark (.running 0)
    (innerFrame (used + 1) count leftFrame) tail rfl
  have hfirst : steps machine
      ⟨.running machine.start, layout used (count + 1) bound gap input leftFrame⟩ (used + 1) =
      ⟨.running 6, fromRight (List.replicate (used + 1) .zero ++ .mark :: leftFrame)
        (List.replicate count .one ++ .mark :: tail)⟩ := by
    apply chain (k := 1) (by simpa [layout, tail, machine, List.append_assoc] using hz)
    simpa [List.replicate_succ, tail, List.append_assoc] using ho
  have hseek : steps machine
      ⟨.running 6, fromRight (List.replicate (used + 1) .zero ++ .mark :: leftFrame)
        (List.replicate count .one ++ .mark :: tail)⟩ count =
      ⟨.running 6, fromRight (innerFrame (used + 1) count leftFrame) (.mark :: tail)⟩ := by
    simpa [innerFrame, List.append_assoc] using hs
  have ht := chain (chain hfirst hseek) (k := 1) hm
  have htime : used + 1 + count + 1 = used + count + 2 := by omega
  rw [htime] at ht
  simpa only [BoundedUnary.layout, List.replicate_zero, List.nil_append, tail] using ht

/-- A successful validator call returns across the intact item counter. -/
theorem return_to_count (used count bound gap : Nat) (input leftFrame : List Symbol) :
    steps machine ⟨.running 7,
      BoundedUnary.layout 0 bound gap input (innerFrame used count leftFrame)⟩
      (used + count + 3) =
      ⟨.running machine.start, layout used count bound gap input leftFrame⟩ := by
  let tail := List.replicate bound Symbol.one ++ List.replicate gap .blank ++ .mark :: input
  let word := List.replicate count Symbol.one ++ List.replicate used .zero
  have hleft : step machine
      ⟨.running 7, fromRight (.mark :: innerFrame used count leftFrame) tail⟩ =
      ⟨.running 8, fromRight (innerFrame used count leftFrame) (.mark :: tail)⟩ := by
    cases bound <;> cases gap <;> rfl
  have hmark := step_left machine 8 .mark .mark (.running 10)
    (word ++ .mark :: leftFrame) tail rfl
  have hscan := scan_left machine 10 id word (.mark :: leftFrame) (.mark :: tail) (by
    intro s hs
    have hmem : s = .one ∨ s = .zero := by
      simp only [word, List.mem_append, List.mem_replicate] at hs
      rcases hs with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    rcases hmem with rfl | rfl <;> rfl)
  have hhome := step_right machine 10 .mark .mark (.running 5) leftFrame
    (word.reverse ++ .mark :: tail) rfl
  have hfirst : steps machine
      ⟨.running 7, BoundedUnary.layout 0 bound gap input (innerFrame used count leftFrame)⟩ 2 =
      ⟨.running 10, fromLeft (word ++ .mark :: leftFrame) (.mark :: tail)⟩ := by
    apply chain (j := 1) (k := 1) (by simpa [BoundedUnary.layout, tail] using hleft)
    simpa [innerFrame, word, tail, List.append_assoc] using hmark
  have ht := chain hfirst (chain hscan (k := 1) (by simpa using hhome))
  have htime : 2 + (word.length + 1) = used + count + 3 := by simp [word]; omega
  rw [htime] at ht
  simpa [layout, tail, word, List.reverse_append, List.append_assoc, machine] using ht

/-- Exhausted item counts skip the reusable bound and stop at the next field. -/
theorem finish (used bound gap : Nat) (input leftFrame : List Symbol) :
    steps machine ⟨.running machine.start, layout used 0 bound gap input leftFrame⟩
      (used + bound + gap + 2) = ⟨.halted .accept, exitTape used bound gap input leftFrame⟩ := by
  let word := List.replicate bound Symbol.one ++ List.replicate gap .blank
  have hz := scan_right machine 5 id (List.replicate used .zero) (.mark :: leftFrame)
    (.mark :: (word ++ .mark :: input)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have hm := step_right machine 5 .mark .mark (.running 9)
    (List.replicate used .zero ++ .mark :: leftFrame) (word ++ .mark :: input) rfl
  have hs := scan_right machine 9 id word
    (.mark :: (List.replicate used .zero ++ .mark :: leftFrame)) (.mark :: input) (by
      intro s hs
      have hmem : s = .one ∨ s = .blank := by
        simp only [word, List.mem_append, List.mem_replicate] at hs
        rcases hs with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      rcases hmem with rfl | rfl <;> rfl)
  have he := step_right machine 9 .mark .mark (.halted .accept)
    (word.reverse ++ .mark :: (List.replicate used .zero ++ .mark :: leftFrame)) input rfl
  have hfirst : steps machine
      ⟨.running machine.start, layout used 0 bound gap input leftFrame⟩ (used + 1) =
      ⟨.running 9, fromRight (.mark :: (List.replicate used .zero ++ .mark :: leftFrame))
        (word ++ .mark :: input)⟩ := by
    apply chain (k := 1) (by simpa [layout, word, machine, List.append_assoc] using hz)
    simpa [word, List.append_assoc] using hm
  have ht := chain (chain hfirst (by simpa using hs)) (k := 1) he
  have htime : used + 1 + word.length + 1 = used + bound + gap + 2 := by simp [word]; omega
  rw [htime] at ht
  simpa [exitTape, exitFrame, word, List.reverse_append, List.append_assoc] using ht

/-- The count limits consumption; following fields need not be valid. -/
def check (bound : Nat) : Nat → BitString → Bool
  | 0, _ => true
  | count + 1, input =>
      match PrefixCode.parseNat input with
      | none => false
      | some (value, rest) => decide (value < bound) && check bound count rest

def resultTape (used count bound gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) : Tape :=
  match count with
  | 0 => exitTape used bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame
  | remaining + 1 =>
      match PrefixCode.parseNat input with
      | some (value, rest) =>
          if value < bound then resultTape (used + 1) remaining bound (gap + value + 1) rest leftFrame rightFrame
          else BoundedUnary.resultTape 0 bound gap input (innerFrame (used + 1) remaining leftFrame) rightFrame
      | none => BoundedUnary.resultTape 0 bound gap input (innerFrame (used + 1) remaining leftFrame) rightFrame

/-- One successful controller iteration, charged to the consumed field plus
    one item-counter round trip. -/
theorem field_run (used count bound gap value : Nat) (input suffix : BitString)
    (leftFrame rightFrame : List Symbol)
    (hparse : PrefixCode.parseNat input = some (value, suffix)) (hlt : value < bound)
    (budget : Nat) (hb : 2 * (used + (count + 1) + bound + gap + input.length + 4) ≤ budget) :
    ∃ k, k ≤ (value + 2) * budget ∧
      steps machine ⟨.running machine.start,
        layout used (count + 1) bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.running machine.start, layout (used + 1) count bound (gap + value + 1)
          (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ := by
  have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input value suffix hparse)
  simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
  obtain ⟨i, hi, ht⟩ := BoundedUnary.encoded_run 0 bound gap value
    (suffix.map bitToSymbol ++ .blank :: rightFrame) (innerFrame (used + 1) count leftFrame) hlt budget (by omega)
  have hin : (PrefixCode.encodeNat value).map bitToSymbol ++
      (suffix.map bitToSymbol ++ .blank :: rightFrame) = input.map bitToSymbol ++ .blank :: rightFrame := by
    rw [← List.append_assoc, ← List.map_append, PrefixCode.parseNat_reconstruct input value suffix hparse]
  rw [hin, Nat.zero_add] at ht
  obtain ⟨j, hj, hu⟩ := Subroutine.bounded_run BoundedUnary.machine machine embed resume embedded_transition
    _ _ i .accept ht
  have hentry := enter used count bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame
  have hreturn := return_to_count (used + 1) count bound (gap + value + 1)
    (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame
  refine ⟨used + count + 2 + j + (used + 1 + count + 3), ?_, chain (chain hentry hu) hreturn⟩
  have hover : used + count + 2 + (used + 1 + count + 3) ≤ budget := by omega
  have htime := Nat.add_le_add (Nat.le_trans hj hi) hover
  simp only [Nat.add_mul, Nat.one_mul] at htime ⊢
  omega

/-- A malformed or out-of-range field rejects the caller; no continuation can
    turn this subroutine exit into acceptance. -/
theorem reject_run (used count bound gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) (hbad : BoundedUnary.check bound input = false)
    (budget : Nat) (hb : 2 * (used + (count + 1) + bound + gap + input.length + 4) ≤ budget) :
    ∃ k, k ≤ (input.length + 2) * budget ∧
      steps machine ⟨.running machine.start,
        layout used (count + 1) bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted .reject,
          BoundedUnary.resultTape 0 bound gap input (innerFrame (used + 1) count leftFrame) rightFrame⟩ := by
  obtain ⟨i, hi, ht⟩ := BoundedUnary.check_run_by_input 0 bound gap input
    (innerFrame (used + 1) count leftFrame) rightFrame budget (by omega)
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at ht
  obtain ⟨j, hj, hu⟩ := Subroutine.bounded_run BoundedUnary.machine machine embed resume embedded_transition
    _ _ i .reject ht
  refine ⟨used + count + 2 + j, ?_,
    chain (enter used count bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame) hu⟩
  have hover : used + count + 2 ≤ budget := by omega
  have htime := Nat.add_le_add hover (Nat.le_trans hj hi)
  simp only [Nat.add_mul, Nat.one_mul] at htime ⊢
  omega

/-- Total execution, including all malformed binary payloads. The invariant
    `used + count` and `gap + input.length` keeps the scan budget fixed. -/
theorem traverse_run (used count bound gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) (budget : Nat)
    (hb : 2 * (used + count + bound + gap + input.length + 4) ≤ budget) :
    ∃ k, k ≤ (input.length + count + 1) * budget ∧
      steps machine ⟨.running machine.start,
        layout used count bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if check bound count input then .accept else .reject),
          resultTape used count bound gap input leftFrame rightFrame⟩ := by
  induction count generalizing used gap input with
  | zero =>
      have hm := Nat.mul_le_mul_right budget (show 1 ≤ input.length + 0 + 1 by omega)
      refine ⟨used + bound + gap + 2, by omega,
        finish used bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩
  | succ count ih =>
      have hreject (hbad : BoundedUnary.check bound input = false) :
          ∃ k, k ≤ (input.length + (count + 1) + 1) * budget ∧
            steps machine ⟨.running machine.start,
              layout used (count + 1) bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
              ⟨.halted .reject,
                BoundedUnary.resultTape 0 bound gap input (innerFrame (used + 1) count leftFrame) rightFrame⟩ := by
        obtain ⟨k, hk, ht⟩ := reject_run used count bound gap input leftFrame rightFrame hbad budget hb
        exact ⟨k, Nat.le_trans hk (Nat.mul_le_mul_right budget (by omega)), ht⟩
      cases hp : PrefixCode.parseNat input with
      | none =>
          have hbad : BoundedUnary.check bound input = false := by rw [BoundedUnary.check_eq_parse, hp]
          simpa [check, resultTape, hp] using hreject hbad
      | some parsed =>
          obtain ⟨value, rest⟩ := parsed
          by_cases hlt : value < bound
          · have hlen := congrArg List.length (PrefixCode.parseNat_reconstruct input value rest hp)
            simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
            obtain ⟨i, hi, ht⟩ := field_run used count bound gap value input rest leftFrame rightFrame hp hlt budget hb
            obtain ⟨j, hj, hu⟩ := ih (used + 1) (gap + value + 1) rest (by omega)
            refine ⟨i + j, ?_, ?_⟩
            · have hsum := Nat.add_le_add hi hj
              rw [← Nat.add_mul] at hsum
              have heq : value + 2 + (rest.length + count + 1) = input.length + (count + 1) + 1 := by omega
              rwa [heq] at hsum
            · simpa only [check, resultTape, hp, hlt, decide_true, Bool.true_and, ↓reduceIte] using chain ht hu
          · have hbad : BoundedUnary.check bound input = false := by simp [BoundedUnary.check_eq_parse, hp, hlt]
            simpa [check, resultTape, hp, hlt] using hreject hbad

theorem traverse_quadratic (count bound gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 2 * (count + bound + gap + input.length + 4) * (count + bound + gap + input.length + 4) ∧
      steps machine ⟨.running machine.start,
        layout 0 count bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k =
        ⟨.halted (if check bound count input then .accept else .reject),
          resultTape 0 count bound gap input leftFrame rightFrame⟩ := by
  obtain ⟨k, hk, ht⟩ := traverse_run 0 count bound gap input leftFrame rightFrame
    (2 * (count + bound + gap + input.length + 4)) (by simp)
  refine ⟨k, Nat.le_trans hk ?_, ht⟩
  rw [Nat.mul_comm (input.length + count + 1)]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Successful decoded lists have an exact exit tape. This applies to any
    unary prefix code whose encoded values satisfy the bound. -/
theorem resultTape_success (c : PrefixCode α) (value : α → Nat) (bound : Nat)
    (hencode : ∀ x, c.encode x = PrefixCode.encodeNat (value x))
    (hbound : ∀ x, value x < bound)
    (used count gap : Nat) (input : BitString) (values : List α) (suffix : BitString)
    (leftFrame rightFrame : List Symbol)
    (h : PrefixCode.parseItems c count input = some (values, suffix)) :
    resultTape used count bound gap input leftFrame rightFrame =
      exitTape (used + count) bound (gap + (PrefixCode.encodeItems c values).length)
        (suffix.map bitToSymbol ++ .blank :: rightFrame) leftFrame := by
  induction count generalizing used gap input values with
  | zero =>
      cases Option.some.inj h
      rfl
  | succ count ih =>
      obtain ⟨⟨x, rest⟩, hx, htail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨xs, rem⟩, ht, heq⟩ := Option.bind_eq_some_iff.mp htail
      cases Option.some.inj heq
      have hn : PrefixCode.parseNat input = some (value x, rest) := by
        rw [← c.reconstruct input x rest hx, hencode, PrefixCode.parseNat_encodeNat]
      have hrec := ih (used + 1) (gap + value x + 1) rest xs ht
      simp only [resultTape, hn, if_pos (hbound x)]
      simpa [PrefixCode.encodeItems, hencode, PrefixCode.encodeNat_length,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

theorem layout_keepsFrames (used count bound gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame rightFrame
      (layout used count bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame) := by
  refine ⟨[], List.replicate used .zero ++ List.replicate count .one ++ .mark ::
    (List.replicate bound .one ++ List.replicate gap .blank ++ .mark :: input.map bitToSymbol), ?_, ?_⟩
  · cases used <;> cases count <;> rfl
  · cases used <;> cases count <;> simp [layout, fromRight, List.replicate_succ, List.append_assoc]

theorem exitTape_keepsFrames (used bound gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame rightFrame
      (exitTape used bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame) := by
  refine ⟨.mark :: (List.replicate gap .blank ++ List.replicate bound .one ++
    .mark :: List.replicate used .zero), input.map bitToSymbol, ?_, ?_⟩
  · cases input <;> simp [exitTape, exitFrame, fromRight, List.append_assoc]
  · cases input <;> rfl

theorem keepsFrames_outer (used count : Nat) (leftFrame rightFrame : List Symbol) (tape : Tape)
    (h : UnaryLookup.KeepsFrames (innerFrame used count leftFrame) rightFrame tape) :
    UnaryLookup.KeepsFrames leftFrame rightFrame tape := by
  obtain ⟨before, after, hl, hr⟩ := h
  refine ⟨before ++ .mark :: (List.replicate count .one ++ List.replicate used .zero), after, ?_, hr⟩
  simpa only [innerFrame, List.append_assoc, List.cons_append] using hl

theorem resultTape_keepsFrames (used count bound gap : Nat) (input : BitString)
    (leftFrame rightFrame : List Symbol) :
    UnaryLookup.KeepsFrames leftFrame rightFrame
      (resultTape used count bound gap input leftFrame rightFrame) := by
  induction count generalizing used gap input with
  | zero => exact exitTape_keepsFrames used bound gap input leftFrame rightFrame
  | succ count ih =>
      have hfail := keepsFrames_outer (used + 1) count leftFrame rightFrame _
        (BoundedUnary.resultTape_keepsFrames 0 bound gap input (innerFrame (used + 1) count leftFrame) rightFrame)
      cases hp : PrefixCode.parseNat input with
      | none => simpa only [resultTape, hp] using hfail
      | some parsed =>
          obtain ⟨value, rest⟩ := parsed
          by_cases hlt : value < bound
          · simpa only [resultTape, hp, if_pos hlt] using ih (used + 1) (gap + value + 1) rest
          · simpa only [resultTape, hp, if_neg hlt] using hfail

theorem accepts_iff (count bound gap : Nat) (input : BitString) (leftFrame rightFrame : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start,
      layout 0 count bound gap (input.map bitToSymbol ++ .blank :: rightFrame) leftFrame⟩ k).state = .halted .accept) ↔
      check bound count input = true := by
  obtain ⟨k, _, ht⟩ := traverse_quadratic count bound gap input leftFrame rightFrame
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : check bound count input = true
    · exact h
    · have hk := congrArg Config.state ht
      simp only [h] at hk
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept, hj⟩ ⟨.reject, hk⟩)
      rw [hj, hk] at heq
      cases heq
  · intro h
    exact ⟨k, by simpa [h] using congrArg Config.state ht⟩

end PNP.TM.ValidatedFields
