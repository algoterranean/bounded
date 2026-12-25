import PNP.Complexity.ForwardNP.Resolve
import PNP.Complexity.ForwardNP.ValidateCompose
import PNP.Complexity.VerifierToNP

/-!
# Backward direction (self-delimiting): `inNP_verifier_sd L → inNP L`

This file builds the BACKWARD half of the verifier characterisation for the
self-delimiting encoding, toward a complete axiom-free `inNP ↔ inNP_verifier_sd`
(the forward half `inNP_to_verifier_sd` is in `ValidateCompose.lean`).

**Plan (Route B of `doc/plan/np_to_verifier/HANDOFF.md`).** Given an sd-verifier
`tm` for `L` (sound only for `cert ≤ p|input|`), reduce to the proven `++`
backward `verifier_to_np` by:
1. a deterministic **doubling** TM that builds `dbl input ++ [false,true]`
   (= the `encodeSD` prefix) on the tape — the foundational gadget, started here;
2. a length-enforcing wrapper verifier `tm'` (parse the sd-prefix, measure
   `p|input|`, length-check, run `tm`);
3. `verifier_to_np` on the language `L̂` of `tm'` (`++` form), then
   `inNP L̂ → inNP L` via the poly-time map `input ↦ dbl input ++ [false,true]`.

## §1 — blank-terminated ripple-insert (the shift primitive)

`bubbleBlankTM` is the mirror of `bubbleTM` (Resolve.lean) with the halting
sentinel `mark` replaced by `blank`: it inserts a symbol at the head and ripples
the (blank-free) suffix right by one cell, depositing at the first blank. This is
the in-place shift the doubling loop needs (raw input has no `mark` sentinel).
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM

/-- Ripple-insert TM terminating on a **blank** (cf. `bubbleTM`, which terminates on `mark`).
    The 4 states are the carried symbol; carrying `blank` ⇒ re-deposit + halt, else write the
    carried symbol, move right, carry the read one. -/
def bubbleBlankTM : TM 4 where
  start := ⟨0, by omega⟩
  transition q x :=
    if idxSym q = Symbol.blank then
      { nextState := MachineState.halted HaltState.accept, write := Symbol.blank, move := Direction.stay }
    else
      { nextState := MachineState.running (symIdx x), write := idxSym q, move := Direction.right }

theorem step_bubbleBlankTM_ripple (c x : Symbol) (hc : c ≠ Symbol.blank) (t : Tape) (hx : t.head = x) :
    step bubbleBlankTM ⟨MachineState.running (symIdx c), t⟩
      = ⟨MachineState.running (symIdx x), applyMove (t.write c) Direction.right⟩ := by
  unfold step bubbleBlankTM
  simp only [Tape.read, hx, idxSym_symIdx, if_neg hc]

theorem step_bubbleBlankTM_halt (t : Tape) :
    step bubbleBlankTM ⟨MachineState.running (symIdx Symbol.blank), t⟩
      = ⟨MachineState.halted HaltState.accept, t.write Symbol.blank⟩ := by
  unfold step bubbleBlankTM
  simp only [Tape.read, idxSym_symIdx, if_pos rfl]
  show (⟨MachineState.halted HaltState.accept, applyMove (t.write Symbol.blank) Direction.stay⟩ : Config 4) = _
  rfl

/-- **`bubbleBlankTM` ripple run.** Inserts `c` at the front of the blank-free cell-list `w`,
    shifts `w` right one cell, re-deposits the terminating `blank`. Mirror of `bubbleTM_run`. -/
theorem bubbleBlankTM_run : ∀ (w : List Symbol) (c : Symbol) (L : List Symbol),
    c ≠ Symbol.blank → (∀ s ∈ w, s ≠ Symbol.blank) →
    ∃ N, steps bubbleBlankTM
        ⟨MachineState.running (symIdx c),
          ⟨L, (w ++ [Symbol.blank]).headD Symbol.blank, (w ++ [Symbol.blank]).tail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨w.reverse ++ c :: L, Symbol.blank, []⟩⟩
    ∧ ∀ i < N, ∃ q, (steps bubbleBlankTM
        ⟨MachineState.running (symIdx c),
          ⟨L, (w ++ [Symbol.blank]).headD Symbol.blank, (w ++ [Symbol.blank]).tail⟩⟩ i).state
        = MachineState.running q
  | [], c, L, hc, _ => by
      simp only [List.nil_append, List.headD_cons, List.tail_cons]
      refine ⟨2, ?_, ?_⟩
      · rw [show (2 : Nat) = 1 + 1 from rfl, steps_add,
          show steps bubbleBlankTM ⟨MachineState.running (symIdx c), ⟨L, Symbol.blank, []⟩⟩ 1
            = ⟨MachineState.running (symIdx Symbol.blank),
                applyMove ((⟨L, Symbol.blank, []⟩ : Tape).write c) Direction.right⟩ from
          step_bubbleBlankTM_ripple c Symbol.blank hc ⟨L, Symbol.blank, []⟩ rfl,
          show applyMove ((⟨L, Symbol.blank, []⟩ : Tape).write c) Direction.right
            = (⟨c :: L, Symbol.blank, []⟩ : Tape) from by simp [Tape.write, applyMove, Tape.moveRight],
          steps_succ, steps_zero, step_bubbleBlankTM_halt ⟨c :: L, Symbol.blank, []⟩]
        simp [Tape.write]
      · intro i hi
        match i with
        | 0 => exact ⟨symIdx c, rfl⟩
        | 1 =>
            refine ⟨symIdx Symbol.blank, ?_⟩
            rw [show steps bubbleBlankTM ⟨MachineState.running (symIdx c), ⟨L, Symbol.blank, []⟩⟩ 1
              = ⟨MachineState.running (symIdx Symbol.blank), _⟩ from
              step_bubbleBlankTM_ripple c Symbol.blank hc ⟨L, Symbol.blank, []⟩ rfl]
  | a :: w', c, L, hc, hw => by
      simp only [List.cons_append, List.headD_cons, List.tail_cons]
      have ha : a ≠ Symbol.blank := hw a (by simp)
      have hw' : ∀ s ∈ w', s ≠ Symbol.blank := fun s hs => hw s (by simp [hs])
      obtain ⟨N, hN, hpre⟩ := bubbleBlankTM_run w' a (c :: L) ha hw'
      have hstep1 : steps bubbleBlankTM
          ⟨MachineState.running (symIdx c), ⟨L, a, w' ++ [Symbol.blank]⟩⟩ 1
          = ⟨MachineState.running (symIdx a),
              ⟨c :: L, (w' ++ [Symbol.blank]).headD Symbol.blank, (w' ++ [Symbol.blank]).tail⟩⟩ := by
        rw [show steps bubbleBlankTM ⟨MachineState.running (symIdx c), ⟨L, a, w' ++ [Symbol.blank]⟩⟩ 1
            = ⟨MachineState.running (symIdx a),
                applyMove ((⟨L, a, w' ++ [Symbol.blank]⟩ : Tape).write c) Direction.right⟩ from
          step_bubbleBlankTM_ripple c a hc ⟨L, a, w' ++ [Symbol.blank]⟩ rfl]
        congr 1
        cases hh : w' ++ [Symbol.blank] with
        | nil => simp at hh
        | cons z zs => simp [Tape.write, applyMove, Tape.moveRight, hh]
      refine ⟨N + 1, ?_, ?_⟩
      · rw [show N + 1 = 1 + N from by omega, steps_add, hstep1, hN]
        show (⟨MachineState.halted HaltState.accept, ⟨w'.reverse ++ a :: c :: L, Symbol.blank, []⟩⟩ : Config 4) = _
        simp [List.reverse_cons, List.append_assoc]
      · intro i hi
        match i with
        | 0 => exact ⟨symIdx c, rfl⟩
        | j + 1 =>
            rw [show j + 1 = 1 + j from by omega, steps_add, hstep1]
            exact hpre j (by omega)

/-- **`bubbleBlankTM` ripple run (IMPLICIT trailing blank).** Same as `bubbleBlankTM_run` but the
    terminating blank is the tape's implicit blank past the right list (no explicit sentinel). From
    head on `w.headD blank` with right `w.tail` (so the cell-list from the head is exactly `w`,
    blank-free), insert `c` at front, shift `w` right, deposit the implicit blank. This is the form
    the doubling loop needs (raw input has no explicit end blank). -/
theorem bubbleBlankTM_run_impl : ∀ (w : List Symbol) (c : Symbol) (L : List Symbol),
    c ≠ Symbol.blank → (∀ s ∈ w, s ≠ Symbol.blank) →
    ∃ N, steps bubbleBlankTM
        ⟨MachineState.running (symIdx c), ⟨L, w.headD Symbol.blank, w.tail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨w.reverse ++ c :: L, Symbol.blank, []⟩⟩
    ∧ ∀ i < N, ∃ q, (steps bubbleBlankTM
        ⟨MachineState.running (symIdx c), ⟨L, w.headD Symbol.blank, w.tail⟩⟩ i).state
        = MachineState.running q
  | [], c, L, hc, _ => by
      simp only [List.headD_nil, List.tail_nil]
      refine ⟨2, ?_, ?_⟩
      · rw [show (2 : Nat) = 1 + 1 from rfl, steps_add,
          show steps bubbleBlankTM ⟨MachineState.running (symIdx c), ⟨L, Symbol.blank, []⟩⟩ 1
            = ⟨MachineState.running (symIdx Symbol.blank),
                applyMove ((⟨L, Symbol.blank, []⟩ : Tape).write c) Direction.right⟩ from
          step_bubbleBlankTM_ripple c Symbol.blank hc ⟨L, Symbol.blank, []⟩ rfl,
          show applyMove ((⟨L, Symbol.blank, []⟩ : Tape).write c) Direction.right
            = (⟨c :: L, Symbol.blank, []⟩ : Tape) from by simp [Tape.write, applyMove, Tape.moveRight],
          steps_succ, steps_zero, step_bubbleBlankTM_halt ⟨c :: L, Symbol.blank, []⟩]
        simp [Tape.write]
      · intro i hi
        match i with
        | 0 => exact ⟨symIdx c, rfl⟩
        | 1 =>
            refine ⟨symIdx Symbol.blank, ?_⟩
            rw [show steps bubbleBlankTM ⟨MachineState.running (symIdx c), ⟨L, Symbol.blank, []⟩⟩ 1
              = ⟨MachineState.running (symIdx Symbol.blank), _⟩ from
              step_bubbleBlankTM_ripple c Symbol.blank hc ⟨L, Symbol.blank, []⟩ rfl]
  | a :: w', c, L, hc, hw => by
      simp only [List.headD_cons, List.tail_cons]
      have ha : a ≠ Symbol.blank := hw a (by simp)
      have hw' : ∀ s ∈ w', s ≠ Symbol.blank := fun s hs => hw s (by simp [hs])
      obtain ⟨N, hN, hpre⟩ := bubbleBlankTM_run_impl w' a (c :: L) ha hw'
      have hstep1 : steps bubbleBlankTM
          ⟨MachineState.running (symIdx c), ⟨L, a, w'⟩⟩ 1
          = ⟨MachineState.running (symIdx a), ⟨c :: L, w'.headD Symbol.blank, w'.tail⟩⟩ := by
        rw [show steps bubbleBlankTM ⟨MachineState.running (symIdx c), ⟨L, a, w'⟩⟩ 1
            = ⟨MachineState.running (symIdx a),
                applyMove ((⟨L, a, w'⟩ : Tape).write c) Direction.right⟩ from
          step_bubbleBlankTM_ripple c a hc ⟨L, a, w'⟩ rfl]
        congr 1
        cases w' with
        | nil => simp [Tape.write, applyMove, Tape.moveRight]
        | cons z zs => simp [Tape.write, applyMove, Tape.moveRight]
      refine ⟨N + 1, ?_, ?_⟩
      · rw [show N + 1 = 1 + N from by omega, steps_add, hstep1, hN]
        show (⟨MachineState.halted HaltState.accept, ⟨w'.reverse ++ a :: c :: L, Symbol.blank, []⟩⟩ : Config 4) = _
        simp [List.reverse_cons, List.append_assoc]
      · intro i hi
        match i with
        | 0 => exact ⟨symIdx c, rfl⟩
        | j + 1 =>
            rw [show j + 1 = 1 + j from by omega, steps_add, hstep1]
            exact hpre j (by omega)

/-- `bubbleBlankTM` with start state carrying `v` — `seq`-composable. -/
def bubbleInsertBlank (v : Symbol) : TM 4 := { start := symIdx v, transition := bubbleBlankTM.transition }

theorem step_bubbleInsertBlank (v : Symbol) (c : Config 4) :
    step (bubbleInsertBlank v) c = step bubbleBlankTM c := rfl

theorem steps_bubbleInsertBlank (v : Symbol) (cfg : Config 4) (k : Nat) :
    steps (bubbleInsertBlank v) cfg k = steps bubbleBlankTM cfg k := by
  induction k generalizing cfg with
  | zero => rfl
  | succ k ih => rw [steps_succ, steps_succ, ih, step_bubbleInsertBlank]

/-- **Ripple-insert as a `RunTo`.** Insert `v` at the front of the blank-free cell-list `w`,
    shifting `w` right one cell, depositing the terminating `blank`. -/
theorem bubbleInsertBlank_run (v : Symbol) (w L : List Symbol)
    (hv : v ≠ Symbol.blank) (hw : ∀ s ∈ w, s ≠ Symbol.blank) :
    RunTo (bubbleInsertBlank v)
      ⟨L, (w ++ [Symbol.blank]).headD Symbol.blank, (w ++ [Symbol.blank]).tail⟩
      ⟨w.reverse ++ v :: L, Symbol.blank, []⟩ := by
  obtain ⟨N, hN, hpre⟩ := bubbleBlankTM_run w v L hv hw
  refine ⟨N, ?_, ?_⟩
  · rw [show (bubbleInsertBlank v).start = symIdx v from rfl, steps_bubbleInsertBlank]; exact hN
  · intro i hi
    rw [show (bubbleInsertBlank v).start = symIdx v from rfl, steps_bubbleInsertBlank]
    exact hpre i hi

/-- Composable implicit-blank ripple-insert: from the head on `w.headD blank` (cell-list `w` from
    the head, blank-free), insert `v` at front, shift `w` right, deposit the implicit blank. -/
theorem bubbleInsertBlank_run_impl (v : Symbol) (w L : List Symbol)
    (hv : v ≠ Symbol.blank) (hw : ∀ s ∈ w, s ≠ Symbol.blank) :
    RunTo (bubbleInsertBlank v)
      ⟨L, w.headD Symbol.blank, w.tail⟩
      ⟨w.reverse ++ v :: L, Symbol.blank, []⟩ := by
  obtain ⟨N, hN, hpre⟩ := bubbleBlankTM_run_impl w v L hv hw
  refine ⟨N, ?_, ?_⟩
  · rw [show (bubbleInsertBlank v).start = symIdx v from rfl, steps_bubbleInsertBlank]; exact hN
  · intro i hi
    rw [show (bubbleInsertBlank v).start = symIdx v from rfl, steps_bubbleInsertBlank]
    exact hpre i hi

/-- **Exact ripple step count.** The `bubbleBlankTM` ripple over `w` halt-accepts at EXACTLY
    `w.length + 2` steps (each of `|w|` shifts + the final deposit-and-halt). Mirror of
    `bubbleBlankTM_run`'s halt component with the count made explicit (for the `RunBounded`). -/
theorem bubbleBlankTM_steps_exact : ∀ (w : List Symbol) (c : Symbol) (L : List Symbol),
    c ≠ Symbol.blank → (∀ s ∈ w, s ≠ Symbol.blank) →
    steps bubbleBlankTM
        ⟨MachineState.running (symIdx c),
          ⟨L, (w ++ [Symbol.blank]).headD Symbol.blank, (w ++ [Symbol.blank]).tail⟩⟩ (w.length + 2)
      = ⟨MachineState.halted HaltState.accept, ⟨w.reverse ++ c :: L, Symbol.blank, []⟩⟩
  | [], c, L, hc, _ => by
      simp only [List.nil_append, List.headD_cons, List.tail_cons, List.length_nil]
      rw [show (0 + 2 : Nat) = 1 + 1 from rfl, steps_add,
        show steps bubbleBlankTM ⟨MachineState.running (symIdx c), ⟨L, Symbol.blank, []⟩⟩ 1
          = ⟨MachineState.running (symIdx Symbol.blank),
              applyMove ((⟨L, Symbol.blank, []⟩ : Tape).write c) Direction.right⟩ from
          step_bubbleBlankTM_ripple c Symbol.blank hc ⟨L, Symbol.blank, []⟩ rfl,
        show applyMove ((⟨L, Symbol.blank, []⟩ : Tape).write c) Direction.right
          = (⟨c :: L, Symbol.blank, []⟩ : Tape) from by simp [Tape.write, applyMove, Tape.moveRight],
        steps_succ, steps_zero, step_bubbleBlankTM_halt ⟨c :: L, Symbol.blank, []⟩]
      simp [Tape.write]
  | a :: w', c, L, hc, hw => by
      simp only [List.cons_append, List.headD_cons, List.tail_cons, List.length_cons]
      have ha : a ≠ Symbol.blank := hw a (by simp)
      have hw' : ∀ s ∈ w', s ≠ Symbol.blank := fun s hs => hw s (by simp [hs])
      have hstep1 : steps bubbleBlankTM
          ⟨MachineState.running (symIdx c), ⟨L, a, w' ++ [Symbol.blank]⟩⟩ 1
          = ⟨MachineState.running (symIdx a),
              ⟨c :: L, (w' ++ [Symbol.blank]).headD Symbol.blank, (w' ++ [Symbol.blank]).tail⟩⟩ := by
        rw [show steps bubbleBlankTM ⟨MachineState.running (symIdx c), ⟨L, a, w' ++ [Symbol.blank]⟩⟩ 1
            = ⟨MachineState.running (symIdx a),
                applyMove ((⟨L, a, w' ++ [Symbol.blank]⟩ : Tape).write c) Direction.right⟩ from
          step_bubbleBlankTM_ripple c a hc ⟨L, a, w' ++ [Symbol.blank]⟩ rfl]
        congr 1
        cases hh : w' ++ [Symbol.blank] with
        | nil => simp at hh
        | cons z zs => simp [Tape.write, applyMove, Tape.moveRight, hh]
      rw [show w'.length + 1 + 2 = 1 + (w'.length + 2) from by omega, steps_add, hstep1,
        bubbleBlankTM_steps_exact w' a (c :: L) ha hw']
      show (⟨MachineState.halted HaltState.accept, ⟨w'.reverse ++ a :: c :: L, Symbol.blank, []⟩⟩ : Config 4) = _
      simp [List.reverse_cons, List.append_assoc]

/-- **Ripple-insert step bound.** `bubbleInsertBlank v` over `w` halt-accepts within `w.length + 2`
    steps. The O(n) brick that makes the doubling loop O(n²). -/
theorem bubbleInsertBlank_runBounded (v : Symbol) (w L : List Symbol)
    (hv : v ≠ Symbol.blank) (hw : ∀ s ∈ w, s ≠ Symbol.blank) :
    RunBounded (bubbleInsertBlank v)
      ⟨L, (w ++ [Symbol.blank]).headD Symbol.blank, (w ++ [Symbol.blank]).tail⟩
      ⟨w.reverse ++ v :: L, Symbol.blank, []⟩ (w.length + 2) := by
  refine runBounded_of_run_halted (bubbleInsertBlank v) _ _ (w.length + 2)
    (bubbleInsertBlank_run v w L hv hw) ?_
  rw [show (bubbleInsertBlank v).start = symIdx v from rfl, steps_bubbleInsertBlank,
    bubbleBlankTM_steps_exact w v L hv hw]

-- ============================================================================
-- §2 — the doubling loop body: double one bit + advance the `mark` cursor.
-- Invariant `⟨DP, mark, b :: todo ++ [blank]⟩` (DP = doubled-prefix reversed; the
-- explicit trailing blank is the ripple sentinel, materialised in setup). The
-- body inserts a copy of `b` (ripple), walks back to the mark, and advances it
-- past both copies: `⟨DP, mark, b::todo++[blank]⟩ → ⟨b::b::DP, mark, todo++[blank]⟩`.
-- ============================================================================

/-- One doubling step: peek the bit after the mark, duplicate it (ripple-insert), return to the
    mark, advance the mark past both copies. -/
def dblBody : TM (1 + ((1 + 4 + 4) + (1 + (6 + 6)))) :=
  seq moveRightOnce
    (seq (dispatch_by_bit (bubbleInsertBlank Symbol.zero) (bubbleInsertBlank Symbol.one))
      (seq walkLeftToMark (seq swapMarkRight swapMarkRight)))

/-- `dblBody` doubles the bit `b` just right of the cursor and advances the cursor. -/
theorem dblBody_run (DP todo : List Symbol) (b : Symbol)
    (hb : b = Symbol.zero ∨ b = Symbol.one)
    (htodob : ∀ s ∈ todo, s ≠ Symbol.blank) (htodom : ∀ s ∈ todo, s ≠ Symbol.mark) :
    RunTo dblBody ⟨DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩
      ⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩ := by
  have hbb : b ≠ Symbol.blank := by rcases hb with rfl | rfl <;> decide
  have hbm : b ≠ Symbol.mark := by rcases hb with rfl | rfl <;> decide
  -- s1: move right onto b
  have s1 : RunTo moveRightOnce ⟨DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩
      ⟨Symbol.mark :: DP, b, todo ++ [Symbol.blank]⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩
      rwa [show (⟨DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩ : Tape).moveRight
          = ⟨Symbol.mark :: DP, b, todo ++ [Symbol.blank]⟩ from by simp [Tape.moveRight]] at this)
  -- s2: duplicate b via the dispatched ripple-insert
  have hwb : ∀ s ∈ b :: todo, s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hbb
    · exact htodob s h
  have hins : RunTo (bubbleInsertBlank b) ⟨Symbol.mark :: DP, b, todo ++ [Symbol.blank]⟩
      ⟨todo.reverse ++ b :: b :: Symbol.mark :: DP, Symbol.blank, []⟩ := by
    have h := bubbleInsertBlank_run b (b :: todo) (Symbol.mark :: DP) hbb hwb
    rwa [show ((b :: todo) ++ [Symbol.blank]).headD Symbol.blank = b from rfl,
      show ((b :: todo) ++ [Symbol.blank]).tail = todo ++ [Symbol.blank] from rfl,
      show (b :: todo).reverse ++ b :: Symbol.mark :: DP
          = todo.reverse ++ b :: b :: Symbol.mark :: DP from by simp] at h
  have s2 : RunTo (dispatch_by_bit (bubbleInsertBlank Symbol.zero) (bubbleInsertBlank Symbol.one))
      ⟨Symbol.mark :: DP, b, todo ++ [Symbol.blank]⟩
      ⟨todo.reverse ++ b :: b :: Symbol.mark :: DP, Symbol.blank, []⟩ := by
    rcases hb with rfl | rfl
    · exact dispatch_zero_run _ _ _ _ rfl hins
    · exact dispatch_one_run _ _ _ _ rfl hins
  -- s3: walk left back to the mark
  have s3 : RunTo walkLeftToMark ⟨todo.reverse ++ b :: b :: Symbol.mark :: DP, Symbol.blank, []⟩
      ⟨DP, Symbol.mark, b :: b :: todo ++ [Symbol.blank]⟩ := by
    have hpre : ∀ s ∈ todo.reverse ++ [b, b], s ≠ Symbol.mark := by
      intro s hs; rcases List.mem_append.1 hs with h | h
      · exact htodom s (List.mem_reverse.1 h)
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; exact hbm
        · rcases List.mem_cons.1 h with h | h
          · rw [h]; exact hbm
          · simp at h
    have h := walkLeftToMark_run (todo.reverse ++ [b, b]) [] Symbol.blank DP (by decide) hpre
    rw [show (todo.reverse ++ [b, b]) ++ Symbol.mark :: DP
          = todo.reverse ++ b :: b :: Symbol.mark :: DP from by simp,
        show (todo.reverse ++ [b, b]).reverse ++ Symbol.blank :: []
          = b :: b :: todo ++ [Symbol.blank] from by simp] at h
    exact h
  -- s4, s5: advance the mark past both copies
  have s4 : RunTo swapMarkRight ⟨DP, Symbol.mark, b :: b :: todo ++ [Symbol.blank]⟩
      ⟨b :: DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩ :=
    swapMarkRight_run DP (b :: todo ++ [Symbol.blank]) b
  have s5 : RunTo swapMarkRight ⟨b :: DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩
      ⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩ :=
    swapMarkRight_run (b :: DP) (todo ++ [Symbol.blank]) b
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 s5)))

-- ============================================================================
-- §3 — the doubling loop. `loop_with_exit` dispatches on the HEAD, so the loop
-- invariant keeps the head on the NEXT bit (exit on `blank`). `dblLoopBody` is
-- §2's gadget sequence reordered to end with the head on the next cell.
-- ============================================================================

/-- Post-ripple processing: from the far-right blank after the ripple, walk back to the cursor mark,
    advance it past both copies, and step onto the next cell. -/
def dblPost : TM (1 + (6 + (6 + 1))) :=
  seq walkLeftToMark (seq swapMarkRight (seq swapMarkRight moveRightOnce))

theorem dblPost_run (DP todo : List Symbol) (b : Symbol)
    (hbm : b ≠ Symbol.mark) (htodom : ∀ s ∈ todo, s ≠ Symbol.mark) :
    RunTo dblPost ⟨todo.reverse ++ b :: b :: Symbol.mark :: DP, Symbol.blank, []⟩
      ⟨Symbol.mark :: b :: b :: DP, (todo ++ [Symbol.blank]).headD Symbol.blank,
        (todo ++ [Symbol.blank]).tail⟩ := by
  have s3 : RunTo walkLeftToMark ⟨todo.reverse ++ b :: b :: Symbol.mark :: DP, Symbol.blank, []⟩
      ⟨DP, Symbol.mark, b :: b :: todo ++ [Symbol.blank]⟩ := by
    have hpre : ∀ s ∈ todo.reverse ++ [b, b], s ≠ Symbol.mark := by
      intro s hs; rcases List.mem_append.1 hs with h | h
      · exact htodom s (List.mem_reverse.1 h)
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; exact hbm
        · rcases List.mem_cons.1 h with h | h
          · rw [h]; exact hbm
          · simp at h
    have h := walkLeftToMark_run (todo.reverse ++ [b, b]) [] Symbol.blank DP (by decide) hpre
    rw [show (todo.reverse ++ [b, b]) ++ Symbol.mark :: DP
          = todo.reverse ++ b :: b :: Symbol.mark :: DP from by simp,
        show (todo.reverse ++ [b, b]).reverse ++ Symbol.blank :: []
          = b :: b :: todo ++ [Symbol.blank] from by simp] at h
    exact h
  have s4 : RunTo swapMarkRight ⟨DP, Symbol.mark, b :: b :: todo ++ [Symbol.blank]⟩
      ⟨b :: DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩ :=
    swapMarkRight_run DP (b :: todo ++ [Symbol.blank]) b
  have s5 : RunTo swapMarkRight ⟨b :: DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩
      ⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩ :=
    swapMarkRight_run (b :: DP) (todo ++ [Symbol.blank]) b
  have s6 : RunTo moveRightOnce ⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩
      ⟨Symbol.mark :: b :: b :: DP, (todo ++ [Symbol.blank]).headD Symbol.blank,
        (todo ++ [Symbol.blank]).tail⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩
      rwa [show (⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩ : Tape).moveRight
          = ⟨Symbol.mark :: b :: b :: DP, (todo ++ [Symbol.blank]).headD Symbol.blank,
              (todo ++ [Symbol.blank]).tail⟩ from by
        cases todo <;> simp [Tape.moveRight]] at this)
  exact RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 s6))

/-- Loop-ready doubling body, as a TOP-LEVEL `dispatch_by_bit` (so `dispatch_by_bit_no_revisit`
    discharges the loop's no-revisit). Head starts ON the bit `b`, ends on the NEXT cell:
    `⟨mark::DP, b, todo++[blank]⟩ → ⟨mark::b::b::DP, (todo++[blank]).headD blank, (todo++[blank]).tail⟩`. -/
def dblLoopBody : TM (1 + (4 + (1 + (6 + (6 + 1)))) + (4 + (1 + (6 + (6 + 1))))) :=
  dispatch_by_bit (seq (bubbleInsertBlank Symbol.zero) dblPost) (seq (bubbleInsertBlank Symbol.one) dblPost)

theorem dblLoopBody_run (DP todo : List Symbol) (b : Symbol)
    (hb : b = Symbol.zero ∨ b = Symbol.one)
    (htodob : ∀ s ∈ todo, s ≠ Symbol.blank) (htodom : ∀ s ∈ todo, s ≠ Symbol.mark) :
    RunTo dblLoopBody ⟨Symbol.mark :: DP, b, todo ++ [Symbol.blank]⟩
      ⟨Symbol.mark :: b :: b :: DP, (todo ++ [Symbol.blank]).headD Symbol.blank,
        (todo ++ [Symbol.blank]).tail⟩ := by
  have hbb : b ≠ Symbol.blank := by rcases hb with rfl | rfl <;> decide
  have hbm : b ≠ Symbol.mark := by rcases hb with rfl | rfl <;> decide
  have hwb : ∀ s ∈ b :: todo, s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hbb
    · exact htodob s h
  have hins : RunTo (bubbleInsertBlank b) ⟨Symbol.mark :: DP, b, todo ++ [Symbol.blank]⟩
      ⟨todo.reverse ++ b :: b :: Symbol.mark :: DP, Symbol.blank, []⟩ := by
    have h := bubbleInsertBlank_run b (b :: todo) (Symbol.mark :: DP) hbb hwb
    rwa [show ((b :: todo) ++ [Symbol.blank]).headD Symbol.blank = b from rfl,
      show ((b :: todo) ++ [Symbol.blank]).tail = todo ++ [Symbol.blank] from rfl,
      show (b :: todo).reverse ++ b :: Symbol.mark :: DP
          = todo.reverse ++ b :: b :: Symbol.mark :: DP from by simp] at h
  have hpost := dblPost_run DP todo b hbm htodom
  rcases hb with rfl | rfl
  · exact dispatch_zero_run _ _ _ _ rfl (RunTo.seq hins hpost)
  · exact dispatch_one_run _ _ _ _ rfl (RunTo.seq hins hpost)

/-- **`dblPost` step bound** (`todo.length + 11`): `walkLeftToMark` (`≤ todo.length+4`) +
    `swapMarkRight`×2 (3 each) + `moveRightOnce` (1). -/
theorem dblPost_runBounded (DP todo : List Symbol) (b : Symbol)
    (hbm : b ≠ Symbol.mark) (htodom : ∀ s ∈ todo, s ≠ Symbol.mark) :
    RunBounded dblPost ⟨todo.reverse ++ b :: b :: Symbol.mark :: DP, Symbol.blank, []⟩
      ⟨Symbol.mark :: b :: b :: DP, (todo ++ [Symbol.blank]).headD Symbol.blank,
        (todo ++ [Symbol.blank]).tail⟩ (todo.length + 11) := by
  have s3 : RunBounded walkLeftToMark ⟨todo.reverse ++ b :: b :: Symbol.mark :: DP, Symbol.blank, []⟩
      ⟨DP, Symbol.mark, b :: b :: todo ++ [Symbol.blank]⟩ (todo.length + 4) := by
    have hpre : ∀ s ∈ todo.reverse ++ [b, b], s ≠ Symbol.mark := by
      intro s hs; rcases List.mem_append.1 hs with h | h
      · exact htodom s (List.mem_reverse.1 h)
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; exact hbm
        · rcases List.mem_cons.1 h with h | h
          · rw [h]; exact hbm
          · simp at h
    have h := walkLeftToMark_runBounded (todo.reverse ++ [b, b]) [] Symbol.blank DP (by decide) hpre
      (B := todo.length + 4) (by simp only [List.length_append, List.length_reverse,
        List.length_cons, List.length_nil]; omega)
    rw [show (todo.reverse ++ [b, b]) ++ Symbol.mark :: DP
          = todo.reverse ++ b :: b :: Symbol.mark :: DP from by simp,
        show (todo.reverse ++ [b, b]).reverse ++ Symbol.blank :: []
          = b :: b :: todo ++ [Symbol.blank] from by simp] at h
    exact h
  have s4 : RunBounded swapMarkRight ⟨DP, Symbol.mark, b :: b :: todo ++ [Symbol.blank]⟩
      ⟨b :: DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩ 3 :=
    swapMarkRight_runBounded DP (b :: todo ++ [Symbol.blank]) b
  have s5 : RunBounded swapMarkRight ⟨b :: DP, Symbol.mark, b :: todo ++ [Symbol.blank]⟩
      ⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩ 3 :=
    swapMarkRight_runBounded (b :: DP) (todo ++ [Symbol.blank]) b
  have s6 : RunBounded moveRightOnce ⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩
      ⟨Symbol.mark :: b :: b :: DP, (todo ++ [Symbol.blank]).headD Symbol.blank,
        (todo ++ [Symbol.blank]).tail⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded ⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩
    rwa [show (⟨b :: b :: DP, Symbol.mark, todo ++ [Symbol.blank]⟩ : Tape).moveRight
        = ⟨Symbol.mark :: b :: b :: DP, (todo ++ [Symbol.blank]).headD Symbol.blank,
            (todo ++ [Symbol.blank]).tail⟩ from by cases todo <;> simp [Tape.moveRight]] at h
  exact seq_runBounded_compose walkLeftToMark _ _ _ _ (todo.length + 4) 7 s3
    (seq_runBounded_compose swapMarkRight _ _ _ _ 3 4 s4
      (seq_runBounded_compose swapMarkRight moveRightOnce _ _ _ 3 1 s5 s6))

/-- **`dblLoopBody` per-iteration step bound** (`2·todo.length + 15`): the ripple
    (`≤ todo.length+3`) + `dblPost` (`todo.length+11`) + the dispatch step. This is the
    `LoopContinue` brick; the loop runs `|input|` iterations, each `≤ 2|input|+15`, giving O(n²). -/
theorem dblLoopBody_runBounded (DP todo : List Symbol) (b : Symbol)
    (hb : b = Symbol.zero ∨ b = Symbol.one)
    (htodob : ∀ s ∈ todo, s ≠ Symbol.blank) (htodom : ∀ s ∈ todo, s ≠ Symbol.mark) :
    RunBounded dblLoopBody ⟨Symbol.mark :: DP, b, todo ++ [Symbol.blank]⟩
      ⟨Symbol.mark :: b :: b :: DP, (todo ++ [Symbol.blank]).headD Symbol.blank,
        (todo ++ [Symbol.blank]).tail⟩ (2 * todo.length + 15) := by
  have hbb : b ≠ Symbol.blank := by rcases hb with rfl | rfl <;> decide
  have hbm : b ≠ Symbol.mark := by rcases hb with rfl | rfl <;> decide
  have hwb : ∀ s ∈ b :: todo, s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hbb
    · exact htodob s h
  have hins : RunBounded (bubbleInsertBlank b) ⟨Symbol.mark :: DP, b, todo ++ [Symbol.blank]⟩
      ⟨todo.reverse ++ b :: b :: Symbol.mark :: DP, Symbol.blank, []⟩ (todo.length + 3) := by
    have h := bubbleInsertBlank_runBounded b (b :: todo) (Symbol.mark :: DP) hbb hwb
    rwa [show ((b :: todo) ++ [Symbol.blank]).headD Symbol.blank = b from rfl,
      show ((b :: todo) ++ [Symbol.blank]).tail = todo ++ [Symbol.blank] from rfl,
      show (b :: todo).reverse ++ b :: Symbol.mark :: DP
          = todo.reverse ++ b :: b :: Symbol.mark :: DP from by simp] at h
  have hpost := dblPost_runBounded DP todo b hbm htodom
  rcases hb with rfl | rfl
  · exact runBounded_mono (by omega) (dispatch_zero_runBounded _ _ _ _ _ rfl
      (seq_runBounded_compose _ dblPost _ _ _ (todo.length + 3) (todo.length + 11) hins hpost))
  · exact runBounded_mono (by omega) (dispatch_one_runBounded _ _ _ _ _ rfl
      (seq_runBounded_compose _ dblPost _ _ _ (todo.length + 3) (todo.length + 11) hins hpost))

/-- Symbol-level doubling: duplicate each cell. -/
def dblSyms (S : List Symbol) : List Symbol := S.flatMap (fun s => [s, s])

/-- The loop-start config after the doubled prefix `DP` (reversed), with `rem` bits still to double
    (head on the first of `rem`, or the trailing blank when `rem = []`). -/
def dblStart (DP rem : List Symbol) : Tape :=
  ⟨Symbol.mark :: DP, (rem ++ [Symbol.blank]).headD Symbol.blank, (rem ++ [Symbol.blank]).tail⟩

/-- The doubling loop. -/
def dblLoop : TM (1 + (4 + (1 + (6 + (6 + 1)))) + (4 + (1 + (6 + (6 + 1))))) :=
  loop_with_exit dblLoopBody Symbol.blank

/-- **The doubling loop run** (induction on the remaining bits, `DP` accumulator). From `dblStart DP
    rem` the loop reaches `⟨mark :: (dblSyms rem).reverse ++ DP, blank, []⟩`: each iteration doubles
    one bit (`loop_iterate` + `dblLoopBody_run`, no-revisit via `dispatch_by_bit_no_revisit`); the
    empty case exits on the trailing blank. -/
theorem dblLoop_run_gen (DP : List Symbol) : ∀ (rem : List Symbol),
    (∀ s ∈ rem, s = Symbol.zero ∨ s = Symbol.one) →
    RunTo dblLoop (dblStart DP rem) ⟨Symbol.mark :: (dblSyms rem).reverse ++ DP, Symbol.blank, []⟩
  | [], _ => by
      refine ⟨1, ?_, ?_⟩
      · show steps dblLoop ⟨MachineState.running dblLoop.start, dblStart DP []⟩ 1
            = ⟨MachineState.halted HaltState.accept, ⟨Symbol.mark :: (dblSyms []).reverse ++ DP, Symbol.blank, []⟩⟩
        rw [show dblStart DP [] = (⟨Symbol.mark :: DP, Symbol.blank, []⟩ : Tape) from rfl]
        rw [steps_succ, steps_zero]
        exact step_loop_with_exit_exit dblLoopBody Symbol.blank ⟨Symbol.mark :: DP, Symbol.blank, []⟩ rfl
      · intro i hi
        obtain rfl : i = 0 := by omega
        exact ⟨dblLoop.start, rfl⟩
  | b :: rem', hrem => by
      have hb : b = Symbol.zero ∨ b = Symbol.one := hrem b (by simp)
      have hrem' : ∀ s ∈ rem', s = Symbol.zero ∨ s = Symbol.one := fun s hs => hrem s (by simp [hs])
      have hbb : b ≠ Symbol.blank := by rcases hb with rfl | rfl <;> decide
      have htodob : ∀ s ∈ rem', s ≠ Symbol.blank := by
        intro s hs; rcases hrem' s hs with h | h <;> rw [h] <;> decide
      have htodom : ∀ s ∈ rem', s ≠ Symbol.mark := by
        intro s hs; rcases hrem' s hs with h | h <;> rw [h] <;> decide
      -- one loop iteration: double b
      have hbody : RunTo dblLoopBody (dblStart DP (b :: rem')) (dblStart (b :: b :: DP) rem') := by
        have h := dblLoopBody_run DP rem' b hb htodob htodom
        exact h
      have hread : (dblStart DP (b :: rem')).read ≠ Symbol.blank := by
        show b ≠ Symbol.blank; exact hbb
      obtain ⟨M1, hM1₀, hpre1₀⟩ := loop_iterate dblLoopBody Symbol.blank
        (dblStart DP (b :: rem')) (dblStart (b :: b :: DP) rem') hbody hread
        (dispatch_by_bit_no_revisit (seq (bubbleInsertBlank Symbol.zero) dblPost)
          (seq (bubbleInsertBlank Symbol.one) dblPost) (dblStart DP (b :: rem')) (by omega))
      -- coerce to `dblLoop` form (defeq: dblLoop = loop_with_exit dblLoopBody blank, starts agree)
      have hM1 : steps dblLoop ⟨MachineState.running dblLoop.start, dblStart DP (b :: rem')⟩ M1
          = ⟨MachineState.running dblLoop.start, dblStart (b :: b :: DP) rem'⟩ := hM1₀
      have hpre1 : ∀ i ≤ M1, ∃ q,
          (steps dblLoop ⟨MachineState.running dblLoop.start, dblStart DP (b :: rem')⟩ i).state
            = MachineState.running q := hpre1₀
      -- IH: finish doubling rem'
      obtain ⟨N2, hN2, hpre2⟩ := dblLoop_run_gen (b :: b :: DP) rem' hrem'
      refine ⟨M1 + N2, ?_, ?_⟩
      · rw [steps_add, hM1, hN2]
        simp [dblSyms, List.flatMap_cons, List.reverse_append, List.append_assoc]
      · intro i hi
        by_cases h : i ≤ M1
        · exact hpre1 i h
        · obtain ⟨i', rfl⟩ : ∃ i', i = M1 + i' := ⟨i - M1, by omega⟩
          rw [steps_add, hM1]
          exact hpre2 i' (by omega)

-- ============================================================================
-- §3b — the doubling loop STEP BOUND (`dblLoop_runBounded`), O(|rem|²).
-- Via `loop_with_exit_runBounded` with the tape family
-- `T k := dblStart ((dblSyms (rem.take k)).reverse ++ DP) (rem.drop k)` and the
-- uniform per-iteration bound `B ≥ 2|rem|+15` (`dblLoopBody_runBounded`).
-- ============================================================================

/-- The accumulated doubled-prefix grows by `[bk, bk]` per consumed bit (reversed form). -/
theorem dblSyms_take_succ_reverse (rem : List Symbol) (k : Nat) (hk : k < rem.length) :
    (dblSyms (rem.take (k + 1))).reverse = rem[k] :: rem[k] :: (dblSyms (rem.take k)).reverse := by
  rw [List.take_succ_eq_append_getElem hk, dblSyms, List.flatMap_append]
  simp [dblSyms, List.reverse_append]

/-- **Per-iteration `LoopContinue`** for the doubling loop (from `dblLoopBody_runBounded` +
    `dispatch_by_bit_no_revisit` for the no-premature-exit clause; the `i=0` case uses
    `b ≠ blank`). The bound `B` is a parameter so every iteration shares one uniform `B`. -/
theorem dblLoopBody_LoopContinue (DP todo : List Symbol) (b : Symbol)
    (hb : b = Symbol.zero ∨ b = Symbol.one)
    (htodob : ∀ s ∈ todo, s ≠ Symbol.blank) (htodom : ∀ s ∈ todo, s ≠ Symbol.mark)
    (B : Nat) (hB : 2 * todo.length + 15 ≤ B) :
    LoopContinue dblLoopBody Symbol.blank B ⟨Symbol.mark :: DP, b, todo ++ [Symbol.blank]⟩
      ⟨Symbol.mark :: b :: b :: DP, (todo ++ [Symbol.blank]).headD Symbol.blank,
        (todo ++ [Symbol.blank]).tail⟩ := by
  have hbb : b ≠ Symbol.blank := by rcases hb with rfl | rfl <;> decide
  obtain ⟨N, hN, hcfg, hrun⟩ := runBounded_mono hB (dblLoopBody_runBounded DP todo b hb htodob htodom)
  refine ⟨N, hN, hcfg, hrun, ?_⟩
  intro i hi hcontra
  obtain ⟨hstate, hread⟩ := hcontra
  cases i with
  | zero => rw [steps_zero] at hread; exact hbb hread
  | succ j =>
      exact dispatch_by_bit_no_revisit _ _ _ _ (j + 1) (Nat.succ_pos j) hstate

/-- **The doubling loop step bound.** From `dblStart DP rem` the loop reaches the doubled-prefix
    config within `|rem|·B + 1` steps, for any uniform per-iteration bound `B ≥ 2|rem|+15`. -/
theorem dblLoop_runBounded (DP rem : List Symbol)
    (hrem : ∀ s ∈ rem, s = Symbol.zero ∨ s = Symbol.one) (B : Nat) (hB : 2 * rem.length + 15 ≤ B) :
    RunBounded dblLoop (dblStart DP rem)
      ⟨Symbol.mark :: (dblSyms rem).reverse ++ DP, Symbol.blank, []⟩ (rem.length * B + 1) := by
  have hiter : ∀ k, k < rem.length → LoopContinue dblLoopBody Symbol.blank B
      (dblStart ((dblSyms (rem.take k)).reverse ++ DP) (rem.drop k))
      (dblStart ((dblSyms (rem.take (k + 1))).reverse ++ DP) (rem.drop (k + 1))) := by
    intro k hk
    have hbk : rem[k] = Symbol.zero ∨ rem[k] = Symbol.one := hrem _ (List.getElem_mem hk)
    have hrestb : ∀ s ∈ rem.drop (k + 1), s ≠ Symbol.blank := by
      intro s hs; rcases hrem s (List.mem_of_mem_drop hs) with h | h <;> rw [h] <;> decide
    have hrestm : ∀ s ∈ rem.drop (k + 1), s ≠ Symbol.mark := by
      intro s hs; rcases hrem s (List.mem_of_mem_drop hs) with h | h <;> rw [h] <;> decide
    have hB' : 2 * (rem.drop (k + 1)).length + 15 ≤ B := by
      have : (rem.drop (k + 1)).length ≤ rem.length := by rw [List.length_drop]; omega
      omega
    rw [List.drop_eq_getElem_cons hk, dblSyms_take_succ_reverse rem k hk]
    exact dblLoopBody_LoopContinue ((dblSyms (rem.take k)).reverse ++ DP) (rem.drop (k + 1)) rem[k]
      hbk hrestb hrestm B hB'
  have hexit : (dblStart ((dblSyms (rem.take rem.length)).reverse ++ DP) (rem.drop rem.length)).read
      = Symbol.blank := by simp [dblStart, List.take_length, List.drop_length, Tape.read]
  have key := loop_with_exit_runBounded dblLoopBody Symbol.blank rem.length B
    (fun k => dblStart ((dblSyms (rem.take k)).reverse ++ DP) (rem.drop k)) hiter hexit
  simp only [] at key
  rw [show dblStart ((dblSyms (rem.take 0)).reverse ++ DP) (rem.drop 0) = dblStart DP rem from by
        simp [dblSyms, List.take_zero, List.drop_zero],
      show dblStart ((dblSyms (rem.take rem.length)).reverse ++ DP) (rem.drop rem.length)
          = (⟨Symbol.mark :: (dblSyms rem).reverse ++ DP, Symbol.blank, []⟩ : Tape) from by
        simp [dblStart, List.take_length, List.drop_length]] at key
  exact key

-- ============================================================================
-- §3 setup — place the cursor mark left of the input and materialise the
-- trailing-blank sentinel: initTape (b::bs) → dblStart [] ((b::bs).map bitToSymbol).
-- ============================================================================

theorem map_bitToSymbol_bit (l : BitString) (s : Symbol) (hs : s ∈ l.map bitToSymbol) :
    s = Symbol.zero ∨ s = Symbol.one := by
  rw [List.mem_map] at hs; obtain ⟨x, _, rfl⟩ := hs; cases x <;> simp [bitToSymbol]

/-- The doubling setup: prepend the cursor `mark`, then a `walkRightToBlank`/`walkLeftToMark`
    round-trip materialises the explicit trailing blank, then step onto the first input cell. -/
def dblSetup : TM (1 + (1 + (1 + (1 + 1)))) :=
  seq moveLeftOnce
    (seq (writeAndHalt Symbol.mark Direction.stay)
      (seq walkRightToBlank (seq walkLeftToMark moveRightOnce)))

theorem dblSetup_run (b : Bit) (bs : BitString) :
    RunTo dblSetup (initTape (b :: bs)) (dblStart [] ((b :: bs).map bitToSymbol)) := by
  obtain ⟨isyms, hisyms⟩ : ∃ isyms, isyms = (b :: bs).map bitToSymbol := ⟨_, rfl⟩
  rw [← hisyms]
  have hisb : ∀ s ∈ isyms, s ≠ Symbol.blank := by
    intro s hs; rw [hisyms] at hs
    rcases map_bitToSymbol_bit (b :: bs) s hs with h | h <;> rw [h] <;> decide
  have hism : ∀ s ∈ isyms, s ≠ Symbol.mark := by
    intro s hs; rw [hisyms] at hs
    rcases map_bitToSymbol_bit (b :: bs) s hs with h | h <;> rw [h] <;> decide
  have hisrm : ∀ s ∈ isyms.reverse, s ≠ Symbol.mark := fun s hs => hism s (List.mem_reverse.1 hs)
  -- s1: move left off the first cell
  have s1 : RunTo moveLeftOnce (initTape (b :: bs)) ⟨[], Symbol.blank, isyms⟩ :=
    RunTo.ofStep moveLeftOnce (by
      have := step_moveLeftOnce (initTape (b :: bs))
      rwa [show (initTape (b :: bs)).moveLeft = ⟨[], Symbol.blank, isyms⟩ from by
        rw [hisyms]
        show (⟨[], bitToSymbol b, bs.map bitToSymbol⟩ : Tape).moveLeft = _
        simp [Tape.moveLeft]] at this)
  -- s2: write the cursor mark
  have s2 : RunTo (writeAndHalt Symbol.mark Direction.stay) ⟨[], Symbol.blank, isyms⟩
      ⟨[], Symbol.mark, isyms⟩ :=
    RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay) (by
      have := step_writeAndHalt Symbol.mark Direction.stay ⟨[], Symbol.blank, isyms⟩
      rwa [show applyMove ((⟨[], Symbol.blank, isyms⟩ : Tape).write Symbol.mark) Direction.stay
          = ⟨[], Symbol.mark, isyms⟩ from by simp [Tape.write, applyMove]] at this)
  -- s3: walk right to the (implicit) trailing blank
  have s3 : RunTo walkRightToBlank ⟨[], Symbol.mark, isyms⟩ ⟨isyms.reverse ++ [Symbol.mark], Symbol.blank, []⟩ := by
    have h := walkRightToBlank_run_gen [] isyms Symbol.mark (by decide) hisb
    rwa [show isyms.reverse ++ [Symbol.mark] ++ [] = isyms.reverse ++ [Symbol.mark] from by simp] at h
  -- s4: walk left back to the mark (collecting the blank ⇒ explicit trailing blank)
  have s4 : RunTo walkLeftToMark ⟨isyms.reverse ++ [Symbol.mark], Symbol.blank, []⟩
      ⟨[], Symbol.mark, isyms ++ [Symbol.blank]⟩ := by
    have h := walkLeftToMark_run isyms.reverse [] Symbol.blank [] (by decide) hisrm
    rwa [show isyms.reverse ++ Symbol.mark :: [] = isyms.reverse ++ [Symbol.mark] from rfl,
      show isyms.reverse.reverse ++ Symbol.blank :: [] = isyms ++ [Symbol.blank] from by simp] at h
  -- s5: step onto the first input cell
  have s5 : RunTo moveRightOnce ⟨[], Symbol.mark, isyms ++ [Symbol.blank]⟩ (dblStart [] isyms) :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.mark, isyms ++ [Symbol.blank]⟩
      rwa [show (⟨[], Symbol.mark, isyms ++ [Symbol.blank]⟩ : Tape).moveRight = dblStart [] isyms from by
        cases isyms <;> simp [Tape.moveRight, dblStart]] at this)
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 s5)))

/-- **`dblSetup` step bound** (`2·|isyms|+7`): two single-cell moves/writes + the
    `walkRightToBlank`/`walkLeftToMark` round-trip (each `≤ |isyms|+2`) + a final move. -/
theorem dblSetup_runBounded (b : Bit) (bs : BitString) :
    RunBounded dblSetup (initTape (b :: bs)) (dblStart [] ((b :: bs).map bitToSymbol))
      (2 * ((b :: bs).map bitToSymbol).length + 7) := by
  obtain ⟨isyms, hisyms⟩ : ∃ isyms, isyms = (b :: bs).map bitToSymbol := ⟨_, rfl⟩
  rw [← hisyms]
  have hisb : ∀ s ∈ isyms, s ≠ Symbol.blank := by
    intro s hs; rw [hisyms] at hs
    rcases map_bitToSymbol_bit (b :: bs) s hs with h | h <;> rw [h] <;> decide
  have hism : ∀ s ∈ isyms, s ≠ Symbol.mark := by
    intro s hs; rw [hisyms] at hs
    rcases map_bitToSymbol_bit (b :: bs) s hs with h | h <;> rw [h] <;> decide
  have hisrm : ∀ s ∈ isyms.reverse, s ≠ Symbol.mark := fun s hs => hism s (List.mem_reverse.1 hs)
  have s1 : RunBounded moveLeftOnce (initTape (b :: bs)) ⟨[], Symbol.blank, isyms⟩ 1 := by
    have h := PNP.Complexity.moveLeftOnce_runBounded (initTape (b :: bs))
    rwa [show (initTape (b :: bs)).moveLeft = ⟨[], Symbol.blank, isyms⟩ from by
      rw [hisyms]; show (⟨[], bitToSymbol b, bs.map bitToSymbol⟩ : Tape).moveLeft = _
      simp [Tape.moveLeft]] at h
  have s2 : RunBounded (writeAndHalt Symbol.mark Direction.stay) ⟨[], Symbol.blank, isyms⟩
      ⟨[], Symbol.mark, isyms⟩ 1 := by
    have h := PNP.Complexity.writeAndHalt_runBounded Symbol.mark Direction.stay ⟨[], Symbol.blank, isyms⟩
    rwa [show applyMove ((⟨[], Symbol.blank, isyms⟩ : Tape).write Symbol.mark) Direction.stay
        = ⟨[], Symbol.mark, isyms⟩ from by simp [Tape.write, applyMove]] at h
  have s3 : RunBounded walkRightToBlank ⟨[], Symbol.mark, isyms⟩
      ⟨isyms.reverse ++ [Symbol.mark], Symbol.blank, []⟩ (isyms.length + 2) := by
    have h := walkRightToBlank_run_gen_runBounded [] isyms Symbol.mark (by decide) hisb
      (B := isyms.length + 2) (by omega)
    rwa [show isyms.reverse ++ [Symbol.mark] ++ [] = isyms.reverse ++ [Symbol.mark] from by simp] at h
  have s4 : RunBounded walkLeftToMark ⟨isyms.reverse ++ [Symbol.mark], Symbol.blank, []⟩
      ⟨[], Symbol.mark, isyms ++ [Symbol.blank]⟩ (isyms.length + 2) := by
    have h := walkLeftToMark_runBounded isyms.reverse [] Symbol.blank [] (by decide) hisrm
      (B := isyms.length + 2) (by simp)
    rwa [show isyms.reverse ++ Symbol.mark :: [] = isyms.reverse ++ [Symbol.mark] from rfl,
      show isyms.reverse.reverse ++ Symbol.blank :: [] = isyms ++ [Symbol.blank] from by simp] at h
  have s5 : RunBounded moveRightOnce ⟨[], Symbol.mark, isyms ++ [Symbol.blank]⟩ (dblStart [] isyms) 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded ⟨[], Symbol.mark, isyms ++ [Symbol.blank]⟩
    rwa [show (⟨[], Symbol.mark, isyms ++ [Symbol.blank]⟩ : Tape).moveRight = dblStart [] isyms from by
      cases isyms <;> simp [Tape.moveRight, dblStart]] at h
  have hcomp := seq_runBounded_compose _ _ _ _ _ _ _ s1
    (seq_runBounded_compose _ _ _ _ _ _ _ s2
      (seq_runBounded_compose _ _ _ _ _ _ _ s3
        (seq_runBounded_compose _ _ _ _ _ _ _ s4 s5)))
  exact runBounded_mono (by omega) hcomp

-- ============================================================================
-- §3 teardown — at the loop-done config ⟨mark::DS.reverse, blank, []⟩ (DS = the
-- doubled content), overwrite the cursor mark with the `[false,true]` terminator
-- and return the head to the start (initTape form, up to a stray left blank).
-- ============================================================================

/-- Teardown: write `bitToSymbol false`/`true` where the cursor mark sits, walk left to the start. -/
def dblTeardown : TM (1 + (1 + (1 + (1 + (1 + 1))))) :=
  seq moveLeftOnce
    (seq (writeAndHalt (bitToSymbol false) Direction.stay)
      (seq moveRightOnce
        (seq (writeAndHalt (bitToSymbol true) Direction.stay)
          (seq walkLeftToBlank moveRightOnce))))

theorem dblTeardown_run (DS : List Symbol) (hDSb : ∀ s ∈ DS, s ≠ Symbol.blank) :
    RunTo dblTeardown ⟨Symbol.mark :: DS.reverse, Symbol.blank, []⟩
      ⟨[Symbol.blank], (DS ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
        (DS ++ [bitToSymbol false, bitToSymbol true]).tail⟩ := by
  have hf : bitToSymbol false ≠ Symbol.blank := by decide
  have ht : bitToSymbol true ≠ Symbol.blank := by decide
  have s1 : RunTo moveLeftOnce ⟨Symbol.mark :: DS.reverse, Symbol.blank, []⟩
      ⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩ :=
    RunTo.ofStep moveLeftOnce (by
      have := step_moveLeftOnce ⟨Symbol.mark :: DS.reverse, Symbol.blank, []⟩
      rwa [show (⟨Symbol.mark :: DS.reverse, Symbol.blank, []⟩ : Tape).moveLeft
          = ⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩ from by simp [Tape.moveLeft]] at this)
  have s2 : RunTo (writeAndHalt (bitToSymbol false) Direction.stay) ⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩
      ⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩ :=
    RunTo.ofStep (writeAndHalt (bitToSymbol false) Direction.stay) (by
      have := step_writeAndHalt (bitToSymbol false) Direction.stay ⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩
      rwa [show applyMove ((⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩ : Tape).write (bitToSymbol false)) Direction.stay
          = ⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩ from by simp [Tape.write, applyMove]] at this)
  have s3 : RunTo moveRightOnce ⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩
      ⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩
      rwa [show (⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩ : Tape).moveRight
          = ⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩ from by simp [Tape.moveRight]] at this)
  have s4 : RunTo (writeAndHalt (bitToSymbol true) Direction.stay) ⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩
      ⟨bitToSymbol false :: DS.reverse, bitToSymbol true, []⟩ :=
    RunTo.ofStep (writeAndHalt (bitToSymbol true) Direction.stay) (by
      have := step_writeAndHalt (bitToSymbol true) Direction.stay ⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩
      rwa [show applyMove ((⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩ : Tape).write (bitToSymbol true)) Direction.stay
          = ⟨bitToSymbol false :: DS.reverse, bitToSymbol true, []⟩ from by simp [Tape.write, applyMove]] at this)
  have hleft : ∀ s ∈ bitToSymbol false :: DS.reverse, s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hf
    · exact hDSb s (List.mem_reverse.1 h)
  have s5 : RunTo walkLeftToBlank ⟨bitToSymbol false :: DS.reverse, bitToSymbol true, []⟩
      ⟨[], Symbol.blank, DS ++ [bitToSymbol false, bitToSymbol true]⟩ := by
    have h := walkLeftToBlank_run (bitToSymbol false :: DS.reverse) [] (bitToSymbol true) ht hleft
    rwa [show (bitToSymbol false :: DS.reverse).reverse ++ [bitToSymbol true] ++ []
        = DS ++ [bitToSymbol false, bitToSymbol true] from by simp] at h
  have s6 : RunTo moveRightOnce ⟨[], Symbol.blank, DS ++ [bitToSymbol false, bitToSymbol true]⟩
      ⟨[Symbol.blank], (DS ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
        (DS ++ [bitToSymbol false, bitToSymbol true]).tail⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.blank, DS ++ [bitToSymbol false, bitToSymbol true]⟩
      rwa [show (⟨[], Symbol.blank, DS ++ [bitToSymbol false, bitToSymbol true]⟩ : Tape).moveRight
          = ⟨[Symbol.blank], (DS ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
              (DS ++ [bitToSymbol false, bitToSymbol true]).tail⟩ from by
        cases DS <;> simp [Tape.moveRight]] at this)
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 s6))))

/-- **`dblTeardown` step bound** (`|DS|+8`): four single-cell moves/writes + `walkLeftToBlank`
    (`≤ |DS|+3`) + a final move. -/
theorem dblTeardown_runBounded (DS : List Symbol) (hDSb : ∀ s ∈ DS, s ≠ Symbol.blank) :
    RunBounded dblTeardown ⟨Symbol.mark :: DS.reverse, Symbol.blank, []⟩
      ⟨[Symbol.blank], (DS ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
        (DS ++ [bitToSymbol false, bitToSymbol true]).tail⟩ (DS.length + 8) := by
  have hf : bitToSymbol false ≠ Symbol.blank := by decide
  have ht : bitToSymbol true ≠ Symbol.blank := by decide
  have s1 : RunBounded moveLeftOnce ⟨Symbol.mark :: DS.reverse, Symbol.blank, []⟩
      ⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩ 1 := by
    have h := PNP.Complexity.moveLeftOnce_runBounded ⟨Symbol.mark :: DS.reverse, Symbol.blank, []⟩
    rwa [show (⟨Symbol.mark :: DS.reverse, Symbol.blank, []⟩ : Tape).moveLeft
        = ⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩ from by simp [Tape.moveLeft]] at h
  have s2 : RunBounded (writeAndHalt (bitToSymbol false) Direction.stay)
      ⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩ ⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩ 1 := by
    have h := PNP.Complexity.writeAndHalt_runBounded (bitToSymbol false) Direction.stay
      ⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩
    rwa [show applyMove ((⟨DS.reverse, Symbol.mark, [Symbol.blank]⟩ : Tape).write (bitToSymbol false))
        Direction.stay = ⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩ from by
      simp [Tape.write, applyMove]] at h
  have s3 : RunBounded moveRightOnce ⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩
      ⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded ⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩
    rwa [show (⟨DS.reverse, bitToSymbol false, [Symbol.blank]⟩ : Tape).moveRight
        = ⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩ from by simp [Tape.moveRight]] at h
  have s4 : RunBounded (writeAndHalt (bitToSymbol true) Direction.stay)
      ⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩
      ⟨bitToSymbol false :: DS.reverse, bitToSymbol true, []⟩ 1 := by
    have h := PNP.Complexity.writeAndHalt_runBounded (bitToSymbol true) Direction.stay
      ⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩
    rwa [show applyMove ((⟨bitToSymbol false :: DS.reverse, Symbol.blank, []⟩ : Tape).write
        (bitToSymbol true)) Direction.stay
        = ⟨bitToSymbol false :: DS.reverse, bitToSymbol true, []⟩ from by simp [Tape.write, applyMove]] at h
  have hleft : ∀ s ∈ bitToSymbol false :: DS.reverse, s ≠ Symbol.blank := by
    intro s hs; rcases List.mem_cons.1 hs with h | h
    · rw [h]; exact hf
    · exact hDSb s (List.mem_reverse.1 h)
  have s5 : RunBounded walkLeftToBlank ⟨bitToSymbol false :: DS.reverse, bitToSymbol true, []⟩
      ⟨[], Symbol.blank, DS ++ [bitToSymbol false, bitToSymbol true]⟩ (DS.length + 3) := by
    have h := walkLeftToBlank_runBounded (bitToSymbol false :: DS.reverse) [] (bitToSymbol true) ht hleft
      (B := DS.length + 3) (by simp)
    rwa [show (bitToSymbol false :: DS.reverse).reverse ++ [bitToSymbol true] ++ []
        = DS ++ [bitToSymbol false, bitToSymbol true] from by simp] at h
  have s6 : RunBounded moveRightOnce ⟨[], Symbol.blank, DS ++ [bitToSymbol false, bitToSymbol true]⟩
      ⟨[Symbol.blank], (DS ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
        (DS ++ [bitToSymbol false, bitToSymbol true]).tail⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded
      ⟨[], Symbol.blank, DS ++ [bitToSymbol false, bitToSymbol true]⟩
    rwa [show (⟨[], Symbol.blank, DS ++ [bitToSymbol false, bitToSymbol true]⟩ : Tape).moveRight
        = ⟨[Symbol.blank], (DS ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
            (DS ++ [bitToSymbol false, bitToSymbol true]).tail⟩ from by cases DS <;> simp [Tape.moveRight]] at h
  have hcomp := seq_runBounded_compose _ _ _ _ _ _ _ s1
    (seq_runBounded_compose _ _ _ _ _ _ _ s2
      (seq_runBounded_compose _ _ _ _ _ _ _ s3
        (seq_runBounded_compose _ _ _ _ _ _ _ s4
          (seq_runBounded_compose _ _ _ _ _ _ _ s5 s6))))
  exact runBounded_mono (by omega) hcomp

-- ============================================================================
-- §4 — dblBuild = setup · loop · teardown, and its correctness (up to a stray
-- left blank): builds `dbl input ++ [false,true]` on the tape (initTape form).
-- ============================================================================

/-- The doubling-and-terminate TM. -/
def dblBuild : TM ((1 + (1 + (1 + (1 + 1))))
    + ((1 + (4 + (1 + (6 + (6 + 1)))) + (4 + (1 + (6 + (6 + 1)))))
       + (1 + (1 + (1 + (1 + (1 + 1))))))) :=
  seq dblSetup (seq dblLoop dblTeardown)

/-- `dblBuild` on a nonempty input reaches the doubled-and-terminated tape (head at start, up to a
    stray left blank). -/
theorem dblBuild_run (b : Bit) (bs : BitString) :
    RunTo dblBuild (initTape (b :: bs))
      ⟨[Symbol.blank],
        (dblSyms ((b :: bs).map bitToSymbol) ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
        (dblSyms ((b :: bs).map bitToSymbol) ++ [bitToSymbol false, bitToSymbol true]).tail⟩ := by
  have hbits : ∀ s ∈ (b :: bs).map bitToSymbol, s = Symbol.zero ∨ s = Symbol.one :=
    fun s hs => map_bitToSymbol_bit (b :: bs) s hs
  have hDSb : ∀ s ∈ dblSyms ((b :: bs).map bitToSymbol), s ≠ Symbol.blank := by
    intro s hs
    rw [dblSyms, List.mem_flatMap] at hs
    obtain ⟨x, hx, hsx⟩ := hs
    have hxb : x = Symbol.zero ∨ x = Symbol.one := hbits x hx
    rcases List.mem_cons.1 hsx with h | h
    · rcases hxb with hh | hh <;> rw [h, hh] <;> decide
    · rcases List.mem_cons.1 h with h | h
      · rcases hxb with hh | hh <;> rw [h, hh] <;> decide
      · simp at h
  have hloop := dblLoop_run_gen [] ((b :: bs).map bitToSymbol) hbits
  rw [List.append_nil] at hloop
  exact RunTo.seq (dblSetup_run b bs)
    (RunTo.seq hloop (dblTeardown_run (dblSyms ((b :: bs).map bitToSymbol)) hDSb))

/-- `dblSyms` doubles the length. -/
theorem dblSyms_length (l : List Symbol) : (dblSyms l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hcons : dblSyms (x :: xs) = x :: x :: dblSyms xs := rfl
      rw [hcons, List.length_cons, List.length_cons, ih, List.length_cons]; omega

/-- **`dblBuild` step bound, nonempty input** (`2n²+19n+16`, `n = |input|`): `dblSetup` (`2n+7`) +
    `dblLoop` (`n·(2n+15)+1`, the O(n²) doubling) + `dblTeardown` (`2n+8`). The last input to
    `nseq_nPolyTime_detFirst`. -/
theorem dblBuild_runBounded (b : Bit) (bs : BitString) :
    RunBounded dblBuild (initTape (b :: bs))
      ⟨[Symbol.blank],
        (dblSyms ((b :: bs).map bitToSymbol) ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
        (dblSyms ((b :: bs).map bitToSymbol) ++ [bitToSymbol false, bitToSymbol true]).tail⟩
      (2 * ((b :: bs).length * (b :: bs).length) + 19 * (b :: bs).length + 16) := by
  have hbits : ∀ s ∈ (b :: bs).map bitToSymbol, s = Symbol.zero ∨ s = Symbol.one :=
    fun s hs => map_bitToSymbol_bit (b :: bs) s hs
  have hDSb : ∀ s ∈ dblSyms ((b :: bs).map bitToSymbol), s ≠ Symbol.blank := by
    intro s hs
    rw [dblSyms, List.mem_flatMap] at hs
    obtain ⟨x, hx, hsx⟩ := hs
    have hxb : x = Symbol.zero ∨ x = Symbol.one := hbits x hx
    rcases List.mem_cons.1 hsx with h | h
    · rcases hxb with hh | hh <;> rw [h, hh] <;> decide
    · rcases List.mem_cons.1 h with h | h
      · rcases hxb with hh | hh <;> rw [h, hh] <;> decide
      · simp at h
  have hloop := dblLoop_runBounded [] ((b :: bs).map bitToSymbol) hbits
    (2 * ((b :: bs).map bitToSymbol).length + 15) (Nat.le_refl _)
  rw [List.append_nil] at hloop
  have hcomp := seq_runBounded_compose dblSetup (seq dblLoop dblTeardown) _ _ _ _ _
    (dblSetup_runBounded b bs)
    (seq_runBounded_compose dblLoop dblTeardown _ _ _ _ _ hloop
      (dblTeardown_runBounded (dblSyms ((b :: bs).map bitToSymbol)) hDSb))
  refine runBounded_mono ?_ hcomp
  have e1 : ((b :: bs).map bitToSymbol).length = (b :: bs).length := by rw [List.length_map]
  have e2 : (dblSyms ((b :: bs).map bitToSymbol)).length = 2 * (b :: bs).length := by
    rw [dblSyms_length, e1]
  have e3 : (b :: bs).length * (2 * (b :: bs).length + 15)
      = 2 * ((b :: bs).length * (b :: bs).length) + 15 * (b :: bs).length := by
    rw [Nat.mul_add, Nat.mul_comm (b :: bs).length 15]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (b :: bs).length 2, Nat.mul_assoc]
  rw [e1, e2]; omega

/-- The symbol-level doubling matches `dbl` under `bitToSymbol`. -/
theorem dblSyms_map (l : BitString) : dblSyms (l.map bitToSymbol) = (dbl l).map bitToSymbol := by
  rw [dbl_map_bitToSymbol]; rfl

/-- `dblBuild`'s output tape is `TapeEquiv` to `initTape (dbl (b::bs) ++ [false,true])` (they differ
    only by a stray left blank). -/
theorem dblBuild_tapeEquiv_initTape (b : Bit) (bs : BitString) :
    Tape.TapeEquiv
      ⟨[Symbol.blank],
        (dblSyms ((b :: bs).map bitToSymbol) ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
        (dblSyms ((b :: bs).map bitToSymbol) ++ [bitToSymbol false, bitToSymbol true]).tail⟩
      (initTape (dbl (b :: bs) ++ [false, true])) := by
  have hXY : dblSyms ((b :: bs).map bitToSymbol) ++ [bitToSymbol false, bitToSymbol true]
      = (dbl (b :: bs) ++ [false, true]).map bitToSymbol := by
    rw [List.map_append, dblSyms_map]; rfl
  -- initTape of a nonempty bitstring W: ⟨[], (W.map).headD blank, (W.map).tail⟩
  obtain ⟨c, r, hcr⟩ : ∃ c r, dbl (b :: bs) ++ [false, true] = c :: r := by
    cases dbl (b :: bs) with
    | nil => exact ⟨false, [true], rfl⟩
    | cons x xs => exact ⟨x, xs ++ [false, true], rfl⟩
  rw [hXY, hcr]
  show Tape.TapeEquiv
    ⟨[Symbol.blank], ((c :: r).map bitToSymbol).headD Symbol.blank, ((c :: r).map bitToSymbol).tail⟩
    (initTape (c :: r))
  show Tape.TapeEquiv ⟨[Symbol.blank], bitToSymbol c, (r.map bitToSymbol)⟩
    ⟨[], bitToSymbol c, r.map bitToSymbol⟩
  exact ⟨rfl, Tape.ListEquiv.blank_nil, Tape.ListEquiv.refl _⟩

-- ============================================================================
-- §5a — NTM reachability / acceptance is invariant under `TapeEquiv` (needed to
-- transport `dblBuild`'s ≈-initTape output into the nseq reduction).
-- ============================================================================

/-- One NTM step respects `TapeEquiv` (relational analogue of `step_TapeEquiv'`). -/
theorem NTM.stepRel_tapeEquiv {n : Nat} (N : NTM n) {c1 c2 c1' : Config n}
    (hs : c1.state = c2.state) (ht : Tape.TapeEquiv c1.tape c2.tape)
    (h : NTM.stepRel N c1 c1') :
    ∃ c2', NTM.stepRel N c2 c2' ∧ c1'.state = c2'.state ∧ Tape.TapeEquiv c1'.tape c2'.tape := by
  unfold NTM.stepRel at h ⊢
  cases hst : c1.state with
  | halted hh =>
      rw [hst] at h; subst h
      refine ⟨c2, ?_, hs, ht⟩
      rw [← hs, hst]
  | running q =>
      rw [hst] at h
      obtain ⟨tr, htr, hc1'⟩ := h
      have hread : c1.tape.read = c2.tape.read := ht.1
      refine ⟨⟨tr.nextState, applyMove (c2.tape.write tr.write) tr.move⟩, ?_, ?_, ?_⟩
      · rw [← hs, hst]; exact ⟨tr, by rw [← hread]; exact htr, rfl⟩
      · rw [hc1']
      · rw [hc1']; exact applyMove_TapeEquiv (Tape.write_TapeEquiv ht tr.write) tr.move

/-- NTM reachability respects `TapeEquiv`. -/
theorem NTM.reachIn_tapeEquiv {n : Nat} (N : NTM n) : ∀ (k : Nat) {c1 c2 c1' : Config n},
    c1.state = c2.state → Tape.TapeEquiv c1.tape c2.tape → NTM.reachIn N c1 c1' k →
    ∃ c2', NTM.reachIn N c2 c2' k ∧ c1'.state = c2'.state ∧ Tape.TapeEquiv c1'.tape c2'.tape
  | 0, c1, c2, c1', hs, ht, h => by
      rw [show NTM.reachIn N c1 c1' 0 = (c1' = c1) from rfl] at h
      subst h; exact ⟨c2, rfl, hs, ht⟩
  | k + 1, c1, c2, c1', hs, ht, h => by
      obtain ⟨c1'', hreach, hstep⟩ := h
      obtain ⟨c2'', hreach2, hs'', ht''⟩ := NTM.reachIn_tapeEquiv N k hs ht hreach
      obtain ⟨c2', hstep2, hs', ht'⟩ := NTM.stepRel_tapeEquiv N hs'' ht'' hstep
      exact ⟨c2', ⟨c2'', hreach2, hstep2⟩, hs', ht'⟩

/-- NTM acceptance from a config respects `TapeEquiv`. -/
theorem nAccepts_tapeEquiv_config {n : Nat} (N : NTM n) {c1 c2 : Config n}
    (hs : c1.state = c2.state) (ht : Tape.TapeEquiv c1.tape c2.tape)
    (h : ∃ k c, NTM.reachIn N c1 c k ∧ c.state = MachineState.halted HaltState.accept) :
    ∃ k c, NTM.reachIn N c2 c k ∧ c.state = MachineState.halted HaltState.accept := by
  obtain ⟨k, c, hreach, hacc⟩ := h
  obtain ⟨c2', hreach2, hs', ht'⟩ := NTM.reachIn_tapeEquiv N k hs ht hreach
  exact ⟨k, c2', hreach2, hs' ▸ hacc⟩

-- ============================================================================
-- §6 — the reduction `inNP L̂ → inNP L`: `N := nseq (toNTM dblBuild) N̂` recognises
-- L from N̂ recognising L̂, using `nAccepts_nseq` + the doubling correctness.
-- ============================================================================

/-- The reduction's acceptance core: `nseq (toNTM dblBuild) Nhat` accepts `b::bs` iff `Nhat` accepts
    the doubled-and-terminated string `dbl (b::bs) ++ [false,true]`. -/
theorem dblReduce_nAccepts {m : Nat} (Nhat : NTM m) (b : Bit) (bs : BitString) :
    nAccepts (nseq (TM.toNTM dblBuild) Nhat) (b :: bs)
      ↔ nAccepts Nhat (dbl (b :: bs) ++ [false, true]) := by
  obtain ⟨dout, hdout⟩ : ∃ d : Tape, d = ⟨[Symbol.blank],
      (dblSyms ((b :: bs).map bitToSymbol) ++ [bitToSymbol false, bitToSymbol true]).headD Symbol.blank,
      (dblSyms ((b :: bs).map bitToSymbol) ++ [bitToSymbol false, bitToSymbol true]).tail⟩ := ⟨_, rfl⟩
  obtain ⟨Nstep, hNstep, _⟩ := dblBuild_run b bs
  rw [← hdout] at hNstep
  have hTE : Tape.TapeEquiv dout (initTape (dbl (b :: bs) ++ [false, true])) := by
    rw [hdout]; exact dblBuild_tapeEquiv_initTape b bs
  -- determinism: any accept config dblBuild reaches from initTape (b::bs) equals dout
  have hdet : ∀ (t : Tape) (k : Nat),
      steps dblBuild ⟨MachineState.running dblBuild.start, initTape (b :: bs)⟩ k
        = ⟨MachineState.halted HaltState.accept, t⟩ → t = dout := by
    intro t k hk
    have e1 : steps dblBuild ⟨MachineState.running dblBuild.start, initTape (b :: bs)⟩ (Nstep + k)
        = ⟨MachineState.halted HaltState.accept, dout⟩ := by
      rw [steps_add, hNstep]
      exact steps_halted_fixed dblBuild _ ⟨HaltState.accept, rfl⟩ k
    have e2 : steps dblBuild ⟨MachineState.running dblBuild.start, initTape (b :: bs)⟩ (Nstep + k)
        = ⟨MachineState.halted HaltState.accept, t⟩ := by
      rw [show Nstep + k = k + Nstep from by omega, steps_add, hk]
      exact steps_halted_fixed dblBuild _ ⟨HaltState.accept, rfl⟩ Nstep
    exact congrArg Config.tape (e2.symm.trans e1)
  constructor
  · intro h
    obtain ⟨t, ⟨k₁, hreach1⟩, k₂, c₂, hreach2, hacc2⟩ := (nAccepts_nseq (TM.toNTM dblBuild) Nhat (b :: bs)).1 h
    have htdout : t = dout := hdet t k₁ ((reachIn_toNTM dblBuild _ _ k₁).1 hreach1).symm
    rw [htdout] at hreach2
    exact nAccepts_tapeEquiv_config Nhat
      (c1 := ⟨MachineState.running Nhat.start, dout⟩)
      (c2 := ⟨MachineState.running Nhat.start, initTape (dbl (b :: bs) ++ [false, true])⟩)
      rfl hTE ⟨k₂, c₂, hreach2, hacc2⟩
  · intro h
    obtain ⟨k₂, c₂, hreach2, hacc2⟩ :=
      nAccepts_tapeEquiv_config Nhat
        (c1 := ⟨MachineState.running Nhat.start, initTape (dbl (b :: bs) ++ [false, true])⟩)
        (c2 := ⟨MachineState.running Nhat.start, dout⟩) rfl hTE.symm h
    refine (nAccepts_nseq (TM.toNTM dblBuild) Nhat (b :: bs)).2 ⟨dout, ⟨Nstep, ?_⟩, k₂, c₂, hreach2, hacc2⟩
    exact (reachIn_toNTM dblBuild _ _ Nstep).2 hNstep.symm

-- ============================================================================
-- §6b — the empty-input case: dbl [] ++ [false,true] = [false,true].
-- ============================================================================

/-- `dblSetup` on the empty input reaches `dblStart [] []`. -/
theorem dblSetup_run_nil : RunTo dblSetup (initTape ([] : BitString)) (dblStart [] []) := by
  have s1 : RunTo moveLeftOnce (initTape ([] : BitString)) ⟨[], Symbol.blank, [Symbol.blank]⟩ :=
    RunTo.ofStep moveLeftOnce (by
      have := step_moveLeftOnce (initTape ([] : BitString))
      rwa [show (initTape ([] : BitString)).moveLeft = ⟨[], Symbol.blank, [Symbol.blank]⟩ from by
        show (⟨[], Symbol.blank, []⟩ : Tape).moveLeft = _
        simp [Tape.moveLeft]] at this)
  have s2 : RunTo (writeAndHalt Symbol.mark Direction.stay) ⟨[], Symbol.blank, [Symbol.blank]⟩
      ⟨[], Symbol.mark, [Symbol.blank]⟩ :=
    RunTo.ofStep (writeAndHalt Symbol.mark Direction.stay) (by
      have := step_writeAndHalt Symbol.mark Direction.stay ⟨[], Symbol.blank, [Symbol.blank]⟩
      rwa [show applyMove ((⟨[], Symbol.blank, [Symbol.blank]⟩ : Tape).write Symbol.mark) Direction.stay
          = ⟨[], Symbol.mark, [Symbol.blank]⟩ from by simp [Tape.write, applyMove]] at this)
  have s3 : RunTo walkRightToBlank ⟨[], Symbol.mark, [Symbol.blank]⟩ ⟨[Symbol.mark], Symbol.blank, []⟩ :=
    walkRightToBlank_interior_run [] [] [] Symbol.mark (by decide) (by simp)
  have s4 : RunTo walkLeftToMark ⟨[Symbol.mark], Symbol.blank, []⟩ ⟨[], Symbol.mark, [Symbol.blank]⟩ :=
    walkLeftToMark_run [] [] Symbol.blank [] (by decide) (by simp)
  have s5 : RunTo moveRightOnce ⟨[], Symbol.mark, [Symbol.blank]⟩ (dblStart [] []) :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.mark, [Symbol.blank]⟩
      rwa [show (⟨[], Symbol.mark, [Symbol.blank]⟩ : Tape).moveRight = dblStart [] [] from rfl] at this)
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 s5)))

/-- `dblBuild` on the empty input reaches `⟨[blank], false-sym, [true-sym]⟩` (≈ `initTape [false,true]`). -/
theorem dblBuild_run_nil :
    RunTo dblBuild (initTape ([] : BitString))
      ⟨[Symbol.blank], bitToSymbol false, [bitToSymbol true]⟩ :=
  RunTo.seq dblSetup_run_nil
    (RunTo.seq (dblLoop_run_gen [] ([] : List Symbol) (by simp))
      (dblTeardown_run ([] : List Symbol) (by simp)))

/-- `dblSetup` on the empty input, step-bounded (`7`). -/
theorem dblSetup_runBounded_nil :
    RunBounded dblSetup (initTape ([] : BitString)) (dblStart [] []) 7 := by
  have s1 : RunBounded moveLeftOnce (initTape ([] : BitString)) ⟨[], Symbol.blank, [Symbol.blank]⟩ 1 := by
    have h := PNP.Complexity.moveLeftOnce_runBounded (initTape ([] : BitString))
    rwa [show (initTape ([] : BitString)).moveLeft = ⟨[], Symbol.blank, [Symbol.blank]⟩ from by
      show (⟨[], Symbol.blank, []⟩ : Tape).moveLeft = _; simp [Tape.moveLeft]] at h
  have s2 : RunBounded (writeAndHalt Symbol.mark Direction.stay) ⟨[], Symbol.blank, [Symbol.blank]⟩
      ⟨[], Symbol.mark, [Symbol.blank]⟩ 1 := by
    have h := PNP.Complexity.writeAndHalt_runBounded Symbol.mark Direction.stay ⟨[], Symbol.blank, [Symbol.blank]⟩
    rwa [show applyMove ((⟨[], Symbol.blank, [Symbol.blank]⟩ : Tape).write Symbol.mark) Direction.stay
        = ⟨[], Symbol.mark, [Symbol.blank]⟩ from by simp [Tape.write, applyMove]] at h
  have s3 : RunBounded walkRightToBlank ⟨[], Symbol.mark, [Symbol.blank]⟩ ⟨[Symbol.mark], Symbol.blank, []⟩ 2 := by
    have h := walkRightToBlank_interior_runBounded [] [] [] Symbol.mark (by decide) (by simp) (B := 2) (by simp)
    rwa [show ([] : List Symbol) ++ Symbol.blank :: [] = [Symbol.blank] from rfl,
      show ([] : List Symbol).reverse ++ Symbol.mark :: [] = [Symbol.mark] from rfl] at h
  have s4 : RunBounded walkLeftToMark ⟨[Symbol.mark], Symbol.blank, []⟩ ⟨[], Symbol.mark, [Symbol.blank]⟩ 2 := by
    have h := walkLeftToMark_runBounded [] [] Symbol.blank [] (by decide) (by simp) (B := 2) (by simp)
    rwa [show ([] : List Symbol) ++ Symbol.mark :: [] = [Symbol.mark] from rfl,
      show ([] : List Symbol).reverse ++ Symbol.blank :: [] = [Symbol.blank] from rfl] at h
  have s5 : RunBounded moveRightOnce ⟨[], Symbol.mark, [Symbol.blank]⟩ (dblStart [] []) 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded ⟨[], Symbol.mark, [Symbol.blank]⟩
    rwa [show (⟨[], Symbol.mark, [Symbol.blank]⟩ : Tape).moveRight = dblStart [] [] from rfl] at h
  have hcomp := seq_runBounded_compose _ _ _ _ _ _ _ s1
    (seq_runBounded_compose _ _ _ _ _ _ _ s2
      (seq_runBounded_compose _ _ _ _ _ _ _ s3
        (seq_runBounded_compose _ _ _ _ _ _ _ s4 s5)))
  exact runBounded_mono (by omega) hcomp

/-- **`dblBuild` step bound, empty input** (`16 = 7 + 1 + 8 = eval [16,19,2] 0`). The reduction is
    `nseq (toNTM dblBuild) Nhat`, so poly-time needs `dblBuild` to halt within a polynomial
    bound on EVERY input, including `[]`. -/
theorem dblBuild_runBounded_nil :
    RunBounded dblBuild (initTape ([] : BitString))
      ⟨[Symbol.blank], bitToSymbol false, [bitToSymbol true]⟩ 16 := by
  have hloop := dblLoop_runBounded [] ([] : List Symbol) (by simp) 15 (by simp)
  rw [List.append_nil] at hloop
  have hcomp := seq_runBounded_compose dblSetup (seq dblLoop dblTeardown) _ _ _ _ _
    dblSetup_runBounded_nil
    (seq_runBounded_compose dblLoop dblTeardown _ _ _ _ _ hloop
      (dblTeardown_runBounded ([] : List Symbol) (by simp)))
  exact runBounded_mono (by simp) hcomp

/-- `dblBuild`'s empty-input output ≈ `initTape (dbl [] ++ [false,true]) = initTape [false,true]`. -/
theorem dblBuild_tapeEquiv_initTape_nil :
    Tape.TapeEquiv ⟨[Symbol.blank], bitToSymbol false, [bitToSymbol true]⟩
      (initTape (dbl ([] : BitString) ++ [false, true])) := by
  show Tape.TapeEquiv ⟨[Symbol.blank], bitToSymbol false, [bitToSymbol true]⟩
    ⟨[], bitToSymbol false, [bitToSymbol true]⟩
  exact ⟨rfl, Tape.ListEquiv.blank_nil, Tape.ListEquiv.refl _⟩

/-- The reduction's acceptance core on the empty input. -/
theorem dblReduce_nAccepts_nil {m : Nat} (Nhat : NTM m) :
    nAccepts (nseq (TM.toNTM dblBuild) Nhat) ([] : BitString)
      ↔ nAccepts Nhat (dbl ([] : BitString) ++ [false, true]) := by
  obtain ⟨dout, hdout⟩ : ∃ d : Tape, d = ⟨[Symbol.blank], bitToSymbol false, [bitToSymbol true]⟩ := ⟨_, rfl⟩
  obtain ⟨Nstep, hNstep, _⟩ := dblBuild_run_nil
  rw [← hdout] at hNstep
  have hTE : Tape.TapeEquiv dout (initTape (dbl ([] : BitString) ++ [false, true])) := by
    rw [hdout]; exact dblBuild_tapeEquiv_initTape_nil
  have hdet : ∀ (t : Tape) (k : Nat),
      steps dblBuild ⟨MachineState.running dblBuild.start, initTape ([] : BitString)⟩ k
        = ⟨MachineState.halted HaltState.accept, t⟩ → t = dout := by
    intro t k hk
    have e1 : steps dblBuild ⟨MachineState.running dblBuild.start, initTape ([] : BitString)⟩ (Nstep + k)
        = ⟨MachineState.halted HaltState.accept, dout⟩ := by
      rw [steps_add, hNstep]; exact steps_halted_fixed dblBuild _ ⟨HaltState.accept, rfl⟩ k
    have e2 : steps dblBuild ⟨MachineState.running dblBuild.start, initTape ([] : BitString)⟩ (Nstep + k)
        = ⟨MachineState.halted HaltState.accept, t⟩ := by
      rw [show Nstep + k = k + Nstep from by omega, steps_add, hk]
      exact steps_halted_fixed dblBuild _ ⟨HaltState.accept, rfl⟩ Nstep
    exact congrArg Config.tape (e2.symm.trans e1)
  constructor
  · intro h
    obtain ⟨t, ⟨k₁, hreach1⟩, k₂, c₂, hreach2, hacc2⟩ := (nAccepts_nseq (TM.toNTM dblBuild) Nhat []).1 h
    have htdout : t = dout := hdet t k₁ ((reachIn_toNTM dblBuild _ _ k₁).1 hreach1).symm
    rw [htdout] at hreach2
    exact nAccepts_tapeEquiv_config Nhat
      (c1 := ⟨MachineState.running Nhat.start, dout⟩)
      (c2 := ⟨MachineState.running Nhat.start, initTape (dbl ([] : BitString) ++ [false, true])⟩)
      rfl hTE ⟨k₂, c₂, hreach2, hacc2⟩
  · intro h
    obtain ⟨k₂, c₂, hreach2, hacc2⟩ :=
      nAccepts_tapeEquiv_config Nhat
        (c1 := ⟨MachineState.running Nhat.start, initTape (dbl ([] : BitString) ++ [false, true])⟩)
        (c2 := ⟨MachineState.running Nhat.start, dout⟩) rfl hTE.symm h
    refine (nAccepts_nseq (TM.toNTM dblBuild) Nhat []).2 ⟨dout, ⟨Nstep, ?_⟩, k₂, c₂, hreach2, hacc2⟩
    exact (reachIn_toNTM dblBuild _ _ Nstep).2 hNstep.symm

/-- **The reduction acceptance core, ALL inputs.** -/
theorem dblReduce_nAccepts_any {m : Nat} (Nhat : NTM m) (input : BitString) :
    nAccepts (nseq (TM.toNTM dblBuild) Nhat) input
      ↔ nAccepts Nhat (dbl input ++ [false, true]) := by
  cases input with
  | nil => exact dblReduce_nAccepts_nil Nhat
  | cons b bs => exact dblReduce_nAccepts Nhat b bs

-- ============================================================================
-- §6c — poly-time of the reduction NTM: `nseq (toNTM M) Nhat` is nPolyTime when
-- the deterministic first stage `M` has a polynomial step bound + polynomial
-- output length and the second stage `Nhat` is nPolyTime. This is the general
-- engine; instantiated with `M := dblBuild` (output `dbl input ++ [false,true]`,
-- length `2|input|+2`) once `dblBuild`'s `RunBounded` is available.
-- ============================================================================

/-- **General `nseq` poly-time composition (deterministic first stage).**
    If a deterministic TM `M` runs within `gM|input|` steps producing a tape
    `TapeEquiv` to `initTape (out input)` with `|out input| ≤ gLen|input|`, and the
    NTM `Nhat` is `nPolyTime`, then `nseq (TM.toNTM M) Nhat` is `nPolyTime`.

    The witness bound is `gM + (q ∘ gLen)` where `q` is `Nhat`'s time polynomial:
    the first stage costs `≤ gM|input|`, then `Nhat` runs on a string of length
    `≤ gLen|input|` so costs `≤ q(gLen|input|)`; bounds add under `nseq`. -/
theorem nseq_nPolyTime_detFirst {n m : Nat} (M : TM n) (Nhat : NTM m)
    (out : BitString → BitString) (gM gLen : Polynomial)
    (hM : ∀ input, ∃ tf, RunBounded M (initTape input) tf (Polynomial.eval gM input.length)
            ∧ Tape.TapeEquiv tf (initTape (out input)))
    (hlen : ∀ input, (out input).length ≤ Polynomial.eval gLen input.length)
    (hNhat : nPolyTime Nhat) :
    nPolyTime (nseq (TM.toNTM M) Nhat) := by
  obtain ⟨q, hq⟩ := hNhat
  refine ⟨Polynomial.add gM (Polynomial.compose q gLen), ?_⟩
  intro input hacc
  obtain ⟨tf, hRunB, hTE⟩ := hM input
  obtain ⟨Nstep, hNle, hNstep, hNrun⟩ := hRunB
  -- Lift M's deterministic bounded run into a bounded accepting path of `toNTM M`.
  obtain ⟨k₁, hk₁le, hk₁⟩ :=
    runBounded_toNTM_initConfig_reachAccept M input ⟨Nstep, hNle, hNstep, hNrun⟩
  -- From `nAccepts (nseq …)` recover an accepting run of `Nhat` on `out input`.
  have hNacc : nAccepts Nhat (out input) := by
    obtain ⟨t, ⟨k₁', hr1⟩, k₂x, c₂x, hr2x, hc2x⟩ :=
      (nAccepts_nseq (TM.toNTM M) Nhat input).1 hacc
    -- `M` is deterministic, so the tape it leaves is `tf`.
    have ht : t = tf := by
      have h1 : steps M ⟨MachineState.running M.start, initTape input⟩ k₁'
          = ⟨MachineState.halted HaltState.accept, t⟩ :=
        ((reachIn_toNTM M _ _ k₁').1 hr1).symm
      have e1 : steps M ⟨MachineState.running M.start, initTape input⟩ (Nstep + k₁')
          = ⟨MachineState.halted HaltState.accept, tf⟩ := by
        rw [steps_add, hNstep]; exact steps_halted_fixed M _ ⟨HaltState.accept, rfl⟩ k₁'
      have e2 : steps M ⟨MachineState.running M.start, initTape input⟩ (Nstep + k₁')
          = ⟨MachineState.halted HaltState.accept, t⟩ := by
        rw [show Nstep + k₁' = k₁' + Nstep from by omega, steps_add, h1]
        exact steps_halted_fixed M _ ⟨HaltState.accept, rfl⟩ Nstep
      exact congrArg Config.tape (e2.symm.trans e1)
    subst ht
    exact nAccepts_tapeEquiv_config Nhat
      (c1 := ⟨MachineState.running Nhat.start, t⟩)
      (c2 := NTM.initConfig Nhat (out input)) rfl hTE ⟨k₂x, c₂x, hr2x, hc2x⟩
  -- `Nhat` runs within `q|out input|` steps; transport that path back to start `tf`.
  obtain ⟨k₂, c₂, hr2, hc2, hk₂le⟩ := hq (out input) hNacc
  obtain ⟨c₂', hr2', hstate, _⟩ :=
    NTM.reachIn_tapeEquiv Nhat k₂ (c1 := NTM.initConfig Nhat (out input))
      (c2 := ⟨MachineState.running Nhat.start, tf⟩) rfl hTE.symm hr2
  -- Compose the two bounded paths.
  obtain ⟨k, cf, hkle, hreachF, hcf⟩ :=
    nseq_reachAccept_of_bounded (TM.toNTM M) Nhat (NTM.initConfig (TM.toNTM M) input) tf
      (Polynomial.eval gM input.length) k₂ ⟨_, rfl⟩ ⟨k₁, hk₁le, hk₁⟩
      ⟨k₂, c₂', Nat.le_refl k₂, hr2', hstate ▸ hc2⟩
  have hinit : NTM.initConfig (nseq (TM.toNTM M) Nhat) input
      = liftConfigLeft m (NTM.initConfig (TM.toNTM M) input) := rfl
  refine ⟨k, cf, ?_, hcf, ?_⟩
  · rw [hinit]; exact hreachF
  · calc k ≤ Polynomial.eval gM input.length + k₂ := hkle
      _ ≤ Polynomial.eval gM input.length + Polynomial.eval q (out input).length := by
          omega
      _ ≤ Polynomial.eval gM input.length + Polynomial.eval q (Polynomial.eval gLen input.length) := by
          have := Polynomial.eval_mono q (hlen input); omega
      _ = Polynomial.eval (Polynomial.add gM (Polynomial.compose q gLen)) input.length := by
          rw [Polynomial.eval_add, Polynomial.eval_compose]

-- ============================================================================
-- §6d — instantiate the engine with `dblBuild`: the reduction NTM is nPolyTime.
-- ============================================================================

/-- `[16,19,2]` evaluates to `dblBuild`'s step bound `2k²+19k+16`. -/
theorem eval_gDbl (k : Nat) : Polynomial.eval [16, 19, 2] k = 2 * (k * k) + 19 * k + 16 := by
  show 16 + k * (19 + k * (2 + k * 0)) = 2 * (k * k) + 19 * k + 16
  have h : k * (19 + k * 2) = 19 * k + 2 * (k * k) := by
    rw [Nat.mul_add, Nat.mul_comm k 19, ← Nat.mul_assoc, Nat.mul_comm (k * k) 2]
  rw [Nat.mul_zero, Nat.add_zero, h]; omega

/-- `[2,2]` evaluates to `dblBuild`'s output-length bound `2+2k`. -/
theorem eval_gLen (k : Nat) : Polynomial.eval [2, 2] k = 2 + 2 * k := by
  show 2 + k * (2 + k * 0) = 2 + 2 * k
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm k 2]

/-- **The reduction NTM is poly-time.** Instantiates `nseq_nPolyTime_detFirst` with `dblBuild`
    (step bound `2n²+19n+16`, output `dbl input ++ [false,true]` of length `2n+2`). Combined with
    `dblReduce_nAccepts_any` (the acceptance core), this is the full reduction `inNP L̂ → inNP L`:
    `nseq (toNTM dblBuild) Nhat` recognises `L` (in poly time) whenever `Nhat` recognises `L̂` with
    `L̂ (dbl input ++ [false,true]) ↔ L input`. -/
theorem dblReduce_nPolyTime {m : Nat} (Nhat : NTM m) (hNhat : nPolyTime Nhat) :
    nPolyTime (nseq (TM.toNTM dblBuild) Nhat) := by
  refine nseq_nPolyTime_detFirst dblBuild Nhat (fun input => dbl input ++ [false, true])
    [16, 19, 2] [2, 2] ?_ ?_ hNhat
  · intro input
    cases input with
    | nil =>
        refine ⟨_, runBounded_mono ?_ dblBuild_runBounded_nil, dblBuild_tapeEquiv_initTape_nil⟩
        rw [eval_gDbl]; simp
    | cons b bs =>
        exact ⟨_, runBounded_mono (Nat.le_of_eq (eval_gDbl (b :: bs).length).symm)
          (dblBuild_runBounded b bs), dblBuild_tapeEquiv_initTape b bs⟩
  · intro input
    rw [List.length_append, dbl_length, eval_gLen]
    simp only [List.length_cons, List.length_nil]; omega

-- ============================================================================
-- §7 — assembly: `inNP_verifier_sd L → inNP L`, isolating the one remaining
-- gadget (the length-enforcing wrapper verifier `tm'`).
--
-- With §6 (`dblReduce_nAccepts_any` + `dblReduce_nPolyTime`) the reduction
-- `inNP L̂ → inNP L` is a theorem for any `L̂` with
-- `L̂ (dbl input ++ [false,true]) ↔ L input`. The ONLY remaining content of the
-- backward direction is constructing a deterministic poly-time `tm'` that
-- length-checks and delegates to the sd-verifier `tm` (Route B of the HANDOFF).
-- This section packages everything around that gadget into a clean conditional
-- theorem; the gadget is the `WrapperSpec` interface below.
-- ============================================================================

/-- **Length-enforcing wrapper spec.** `tm'` accepts the self-delimiting string
    `encodeSD input cert'` exactly when the certificate is short
    (`|cert'| ≤ p|input|`) AND the original sd-verifier `tm` accepts it. The
    short-cert guard is what restores perfect soundness: an arbitrary sd-verifier
    `tm` is sound only for `cert ≤ p|input|`, so `tm'` filters out the spurious
    long certificates before delegating to `tm`. This is the one outstanding
    machine-construction for the backward direction (HANDOFF Route B, step 2). -/
def WrapperSpec {n n' : Nat} (tm : TM n) (p : Polynomial) (tm' : TM n') : Prop :=
  ∀ input cert' : BitString,
    accepts tm' (encodeSD input cert')
      ↔ (cert'.length ≤ Polynomial.eval p input.length
          ∧ accepts tm (encodeSD input cert'))

/-- **Guard spec.** A length-check front-end: on `encodeSD input cert'`, `guard`
    halt-ACCEPTS leaving the tape unchanged (up to `TapeEquiv`) when the certificate
    is short, and halt-REJECTS when it is too long. This is the `tm`-INDEPENDENT core
    of the wrapper; the wrapper is `seq guard tm`. Reduces `WrapperSpec` (which mentions
    `tm`) to a self-contained length-decider. -/
def GuardSpec {n : Nat} (guard : TM n) (p : Polynomial) : Prop :=
  ∀ input cert' : BitString,
    (cert'.length ≤ Polynomial.eval p input.length →
       ∃ t', RunTo guard (initTape (encodeSD input cert')) t'
         ∧ Tape.TapeEquiv t' (initTape (encodeSD input cert')))
    ∧ (¬ cert'.length ≤ Polynomial.eval p input.length →
       ∃ t', RunToReject guard (initTape (encodeSD input cert')) t')

/-- **The wrapper reduces to the guard.** `seq guard tm` satisfies `WrapperSpec tm p`
    whenever `guard` satisfies `GuardSpec guard p`: by `seq` semantics, `tm` runs
    exactly on the inputs where `guard` accepts (length OK, tape restored up to
    `TapeEquiv`, so `accepts tm` is preserved), and `seq` rejects outright when `guard`
    rejects (length too long, exclusion of accept by determinism). This isolates the
    remaining backward-direction work to constructing `guard` — which does NOT reference
    the arbitrary verifier `tm`. -/
theorem wrapperSpec_of_guardSpec {n n' : Nat} (guard : TM n') (tm : TM n)
    (p : Polynomial) (hg : GuardSpec guard p) :
    WrapperSpec tm p (PNP.TM.seq guard tm) := by
  intro input cert'
  obtain ⟨hAcc, hRej⟩ := hg input cert'
  by_cases h : cert'.length ≤ Polynomial.eval p input.length
  · -- short cert: `seq guard tm` accepts iff `tm` accepts; the length condition holds.
    obtain ⟨t', hRun, hTE⟩ := hAcc h
    constructor
    · rintro ⟨K, hK⟩
      obtain ⟨k', hk'⟩ :=
        seq_accept_decompose guard tm (initTape (encodeSD input cert')) t' hRun hK
      exact ⟨h, (accepts_TapeEquiv tm (MachineState.running tm.start) hTE).1 ⟨k', hk'⟩⟩
    · rintro ⟨_, htm⟩
      obtain ⟨k', hk'⟩ :=
        (accepts_TapeEquiv tm (MachineState.running tm.start) hTE).2 htm
      exact seq_accept_compose guard tm (initTape (encodeSD input cert')) t' hRun hk'
  · -- long cert: `seq guard tm` halt-rejects, so it cannot accept.
    obtain ⟨t', hRej'⟩ := hRej h
    constructor
    · rintro ⟨K, hK⟩
      obtain ⟨N, hN, _⟩ := RunToReject.seqL hRej'
      exact (steps_accept_reject_excl _ _ hK (congrArg Config.state hN)).elim
    · rintro ⟨hh, _⟩; exact absurd hh h

/-- `encode (dbl input ++ [false,true]) cert' = encodeSD input cert'`: the `++`
    form fed to the wrapper-language verifier IS the self-delimiting encoding. -/
theorem encode_dblPrefix_eq_encodeSD (input cert' : BitString) :
    encode (dbl input ++ [false, true]) cert' = encodeSD input cert' := by
  show (dbl input ++ [false, true]) ++ cert' = dbl input ++ (false :: true :: cert')
  rw [List.append_assoc]; rfl

/-- **Backward direction, modulo the wrapper gadget.** Given the wrapper interface
    `hwrap` (every poly-time sd-verifier `tm` with cert-bound `p` admits a poly-time
    deterministic `tm'` satisfying `WrapperSpec tm p tm'`), every
    `inNP_verifier_sd` language is in `inNP`.

    Proof: extract `tm, p` from `inNP_verifier_sd L`; build the `++`-verifier
    language `L̂ w := ∃ cert' ≤ p|w|, accepts tm' (encode w cert')`. `verifier_to_np`
    gives `inNP L̂`. `WrapperSpec` + `encode_dblPrefix_eq_encodeSD` +
    `Polynomial.eval_mono` give the exact bridge `L̂ (dbl input ++ [false,true]) ↔ L input`.
    Finally `dblReduce_nAccepts_any` + `dblReduce_nPolyTime` turn `inNP L̂` into `inNP L`. -/
theorem inNP_verifier_sd_to_inNP_of_wrapper {L : Problems.Language}
    (h : inNP_verifier_sd L)
    (hwrap : ∀ (k : Nat) (tm : TM k) (q : Polynomial), polyTime tm →
       ∃ k' : Nat, ∃ tm' : TM k', polyTime tm' ∧ WrapperSpec tm q tm') :
    inNP L := by
  obtain ⟨n, tm, p, hpoly, hiff⟩ := h
  obtain ⟨n', tm', hpoly', hspec⟩ := hwrap n tm p hpoly
  -- `L̂`: the `++`-verifier language of `tm'` with the SAME cert polynomial `p`.
  have hLhat : inNP (fun w => ∃ cert' : BitString,
      cert'.length ≤ Polynomial.eval p w.length ∧ accepts tm' (encode w cert')) :=
    verifier_to_np ⟨n', tm', p, hpoly', fun _ => Iff.rfl⟩
  obtain ⟨m, Nhat, hNiff, hNpoly⟩ := hLhat
  -- `|dbl input ++ [false,true]| = 2|input| + 2`.
  have hWlen : ∀ input : BitString,
      (dbl input ++ [false, true]).length = 2 * input.length + 2 := by
    intro input; rw [List.length_append, dbl_length]; rfl
  -- The exact bridge `L̂ (dbl input ++ [false,true]) ↔ L input`.
  have hbridge : ∀ input : BitString,
      (∃ cert' : BitString,
        cert'.length ≤ Polynomial.eval p (dbl input ++ [false, true]).length
          ∧ accepts tm' (encode (dbl input ++ [false, true]) cert'))
        ↔ L input := by
    intro input
    rw [hiff input, hWlen input]
    constructor
    · rintro ⟨cert', _, hacc⟩
      rw [encode_dblPrefix_eq_encodeSD] at hacc
      obtain ⟨hshort, hacctm⟩ := (hspec input cert').1 hacc
      exact ⟨cert', hshort, hacctm⟩
    · rintro ⟨cert, hlen, hacc⟩
      refine ⟨cert, Nat.le_trans hlen (Polynomial.eval_mono p (by omega)), ?_⟩
      rw [encode_dblPrefix_eq_encodeSD]
      exact (hspec input cert).2 ⟨hlen, hacc⟩
  -- Assemble `inNP L` via the doubling reduction.
  refine ⟨_, nseq (TM.toNTM dblBuild) Nhat, ?_, dblReduce_nPolyTime Nhat hNpoly⟩
  intro input
  rw [dblReduce_nAccepts_any, hNiff (dbl input ++ [false, true])]
  exact hbridge input

/-- **`np_equiv_sd` (modulo the wrapper gadget).** The self-delimiting verifier
    characterisation of NP: `inNP L ↔ inNP_verifier_sd L`. The forward half
    (`inNP_to_verifier_sd`) is the proven, axiom-clean theorem in `ValidateCompose`;
    the backward half is `inNP_verifier_sd_to_inNP_of_wrapper`, conditional on the
    `WrapperSpec` gadget. -/
theorem np_equiv_sd {L : Problems.Language}
    (hwrap : ∀ (k : Nat) (tm : TM k) (q : Polynomial), polyTime tm →
       ∃ k' : Nat, ∃ tm' : TM k', polyTime tm' ∧ WrapperSpec tm q tm') :
    inNP L ↔ inNP_verifier_sd L :=
  ⟨inNP_to_verifier_sd, fun h => inNP_verifier_sd_to_inNP_of_wrapper h hwrap⟩

-- ============================================================================
-- §7b — Route A reduction (RECOMMENDED discharge; see HANDOFF 2026-06-09).
--
-- The §7 `…_of_wrapper`/`GuardSpec` path reduces to a deterministic `guard` that
-- must evaluate `p` at `|input|` on the tape `v = dbl input ++ [f,t] ++ cert'` —
-- but `measureMachine_polyBounded` only applies to a CLEAN `initTape input`, and
-- the doubled-input layout of `v` blocks its reuse (an in-place measure would
-- re-implement `measureMachine`). Route A sidesteps this: a direct NTM whose OWN
-- input is `input`, so `Mb` measures on the clean `initTape input`. This section
-- packages everything around that NTM into a clean conditional theorem; the NTM
-- (`SDGuessCheckExists`) is the genuine remaining core (a budget-preserving
-- doubling + bounded guess + `tm`, recognising `encodeSD input cert`).
-- ============================================================================

/-- **The `encodeSD` bounded-guess-check NTM exists.** The Route A core obligation:
    given a measure machine `Mb` laying `budgetTapeFor (p|input|) input` from the CLEAN
    `initTape input`, and a poly-time verifier `tm`, there is a poly-time NTM recognising
    exactly `∃cert≤p|input|, accepts tm (encodeSD input cert)`. (Built as: measure → double
    the clean input to `dbl input ++ [f,t]` preserving the budget → bounded-guess `cert` →
    run `tm` on `encodeSD input cert`. Mirrors `boundedGuessCheck_accepts_iff_exact`, with
    the `encodeSD` builder replacing the bare `++`. The doubling acts BEFORE any cert is
    appended, so the O1 boundary never arises.) -/
def SDGuessCheckExists : Prop :=
  ∀ {Nb N : Nat} (Mb : TM Nb) (tm : TM N) (p pM : Polynomial),
    (∀ input : BitString, ∃ tf : Tape,
        RunBounded Mb (initTape input) tf (Polynomial.eval pM input.length)
          ∧ tf.TapeEquiv (budgetTapeFor (Polynomial.eval p input.length) input)) →
    polyTime tm →
    ∃ (M : Nat) (Nm : NTM M), nPolyTime Nm ∧
      ∀ input : BitString, nAccepts Nm input ↔
        ∃ cert : BitString, cert.length ≤ Polynomial.eval p input.length
          ∧ accepts tm (encodeSD input cert)

/-- **Backward direction via Route A** (modulo the `SDGuessCheckExists` core). Reuses
    `measureMachine_polyBounded` on the CLEAN `initTape input` (no doubled-input layout
    obstruction), then the guess-check NTM recognises `L` directly. This is the recommended
    discharge of `inNP_verifier_sd L → inNP L`; once `SDGuessCheckExists` is built it is
    unconditional (and `np_equiv_sd_routeA` becomes the axiom-clean full equivalence). -/
theorem inNP_verifier_sd_to_inNP_routeA {L : Problems.Language}
    (h : inNP_verifier_sd L) (hgc : SDGuessCheckExists) : inNP L := by
  obtain ⟨N, tm, p, hpoly, hiff⟩ := h
  obtain ⟨Nb, Mb, pM, hMb⟩ := measureMachine_polyBounded p
  obtain ⟨M, Nm, hNpoly, hNiff⟩ := hgc Mb tm p pM hMb hpoly
  refine ⟨M, Nm, ?_, hNpoly⟩
  intro input
  exact (hNiff input).trans (hiff input).symm

/-- **`np_equiv_sd` via Route A.** The self-delimiting verifier characterisation of NP,
    `inNP L ↔ inNP_verifier_sd L`, conditional on the (tractable) `SDGuessCheckExists` core
    rather than the (layout-blocked) `WrapperSpec`/`GuardSpec` gadget. -/
theorem np_equiv_sd_routeA {L : Problems.Language} (hgc : SDGuessCheckExists) :
    inNP L ↔ inNP_verifier_sd L :=
  ⟨inNP_to_verifier_sd, fun h => inNP_verifier_sd_to_inNP_routeA h hgc⟩

-- ============================================================================
-- §7c — Route B' (BEST reduction): `nseq dblBuild (boundedGuessCheck Mb' tm)`.
--
-- Realisation that maximises reuse of ALREADY-PROVEN machinery. Key facts:
--   • `boundedGuessCheck_accepts_iff_exact` takes an ARBITRARY budget `B` and
--     budget-content = NTM input, so feeding it NTM input `w = dbl input ++ [f,t]`
--     and `B = eval p |input|` gives EXACTLY `∃cert≤p|input|, accepts tm (w++cert)
--     = ∃cert≤p|input|, accepts tm (encodeSD input cert)` — for FREE.
--   • `dblReduce_nAccepts_any` / `dblReduce_nPolyTime` (§6, proven, general in the
--     second NTM) lift that from `w` back to `input`.
-- So the ENTIRE backward direction reduces to ONE measure machine `Mb'` on the
-- CLEAN doubled input `dbl input ++ [f,t]` (no doubled-layout clobbering: the cert
-- is guessed AFTER, by `boundedGuessCheck`, never colliding with the measure).
-- ============================================================================

/-- **The doubled-input measure obligation.** A deterministic `Mb` that, from the
    CLEAN `initTape (dbl input ++ [false,true])`, lays the budget block for the EXACT
    fine bound `eval p |input|` (note: `p` of the ORIGINAL length, not the doubled
    length), and for which the resulting `boundedGuessCheck Mb tm` is poly-time. This
    is the single remaining gadget of the backward direction (a measure machine on a
    clean tape — strictly easier than the layout-blocked `GuardSpec`). -/
def DblMeasureVerifier {N : Nat} (tm : TM N) (p : Polynomial) : Prop :=
  ∃ (Nb : Nat) (Mb : TM Nb),
    (∀ input : BitString, ∃ tf : Tape,
        RunTo Mb (initTape (dbl input ++ [false, true])) tf
          ∧ Tape.TapeEquiv tf
              (budgetTapeFor (Polynomial.eval p input.length) (dbl input ++ [false, true])))
      ∧ nPolyTime (boundedGuessCheck Mb tm)

/-- **Backward direction via Route B'** (modulo `DblMeasureVerifier`). The cleanest
    reduction: it reuses the proven `boundedGuessCheck_accepts_iff_exact` (arbitrary
    budget) + `dblReduce_nAccepts_any` / `dblReduce_nPolyTime`, leaving only a measure
    machine on a CLEAN doubled input. Discharging `DblMeasureVerifier` makes
    `np_equiv_sd_dblMeasure` unconditional. -/
theorem inNP_verifier_sd_to_inNP_dblMeasure {L : Problems.Language}
    (h : inNP_verifier_sd L)
    (hdm : ∀ (N : Nat) (tm : TM N) (p : Polynomial), polyTime tm → DblMeasureVerifier tm p) :
    inNP L := by
  obtain ⟨N, tm, p, hpoly, hiff⟩ := h
  obtain ⟨Nb, Mb, hcorrect, hpolytime⟩ := hdm N tm p hpoly
  refine ⟨_, nseq (TM.toNTM dblBuild) (boundedGuessCheck Mb tm),
    ?_, dblReduce_nPolyTime (boundedGuessCheck Mb tm) hpolytime⟩
  intro input
  -- `(dbl input ++ [f,t]) ++ cert = encodeSD input cert`.
  have hkey : ∀ cert : BitString,
      accepts tm ((dbl input ++ [false, true]) ++ cert) = accepts tm (encodeSD input cert) := by
    intro cert
    rw [show (dbl input ++ [false, true]) ++ cert = encodeSD input cert from
        encode_dblPrefix_eq_encodeSD input cert]
  obtain ⟨tf, hRunTo, hTE⟩ := hcorrect input
  rw [dblReduce_nAccepts_any (boundedGuessCheck Mb tm) input,
    boundedGuessCheck_accepts_iff_exact Mb tm (dbl input ++ [false, true])
      (Polynomial.eval p input.length) tf hRunTo hTE, hiff input]
  simp only [hkey]

/-- **`np_equiv_sd` via Route B'.** Full self-delimiting equivalence
    `inNP L ↔ inNP_verifier_sd L`, conditional on the single clean-tape measure
    obligation `DblMeasureVerifier`. -/
theorem np_equiv_sd_dblMeasure {L : Problems.Language}
    (hdm : ∀ (N : Nat) (tm : TM N) (p : Polynomial), polyTime tm → DblMeasureVerifier tm p) :
    inNP L ↔ inNP_verifier_sd L :=
  ⟨inNP_to_verifier_sd, fun h => inNP_verifier_sd_to_inNP_dblMeasure h hdm⟩

-- ============================================================================
-- §7d — `boundedGuessCheck` with budget CONTENT decoupled from the NTM input.
--
-- The proven `boundedGuessCheck_accepts_iff` bakes in budget-content = NTM input.
-- Its proof, however, uses the NTM input ONLY for the measure run `RunTo Mb
-- (initTape input) tf`; the budget content drives `ntmGuessBounded`/`cleanupReposition`
-- purely as a list. So it generalises verbatim to an arbitrary content `w`
-- (NTM input still `input`, conclusion `accepts tm (w ++ cert)`). This unlocks the
-- minimal "Route C": measure on the CLEAN original `input`, then a single `reExpand`
-- gadget re-doubles the budget CONTENT to `w = dbl input ++ [f,t]` — no halving, no
-- doubled-input measure. (`B ≥ 1` case; the `B = 0` corner is a separate add.)
-- ============================================================================

/-- **Soundness, content-generalised.** Mirror of `boundedGuessCheck_accepts_imp`
    with the budget content `w` decoupled from the NTM input `input`. -/
theorem boundedGuessCheck_imp_gen {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input w : BitString) (m : Nat) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : Tape.TapeEquiv tf
      { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate m Symbol.mark })
    (h : nAccepts (boundedGuessCheck Mb tm) input) :
    ∃ cert : BitString, cert.length ≤ m + 1 ∧ accepts tm (w ++ cert) := by
  obtain ⟨t1, ⟨k₁, hM1⟩, hRest1acc⟩ :=
    nseq_reachAccept_imp (TM.toNTM Mb)
      (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
      (NTM.initConfig (TM.toNTM Mb) input) ⟨_, rfl⟩ h
  have ht1 : t1 = tf :=
    RunTo_halt_tape_unique hMb ((reachIn_toNTM Mb _ _ k₁).mp hM1).symm
  subst ht1
  replace hRest1acc := (nReachAccept_TapeEquiv _ _ hTEb).mp hRest1acc
  obtain ⟨t2, ⟨kg, hGuess⟩, hRest2acc⟩ :=
    nseq_reachAccept_imp ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
      { state := MachineState.running 0,
        tape := { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                  right := List.replicate m Symbol.mark } } ⟨_, rfl⟩ hRest1acc
  obtain ⟨cert, hlen, ht2⟩ :=
    reachIn_ntmGuessBounded_halt_inv ((w.map bitToSymbol).reverse ++ [Symbol.mark]) m t2 kg hGuess
  refine ⟨cert, hlen, ?_⟩
  have ht2' : t2 = { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                     head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } := by
    rw [ht2, writeBitsRight_mark_block cert ((w.map bitToSymbol).reverse ++ [Symbol.mark]) m hlen]
    congr 1
    rw [List.map_append, List.reverse_append, List.append_assoc]
  subst ht2'
  obtain ⟨t3, ⟨kc, hClean⟩, hVerifyAcc⟩ :=
    nseq_reachAccept_imp (TM.toNTM cleanupReposition) (TM.toNTM tm)
      { state := MachineState.running cleanupReposition.start,
        tape := { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                  head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
      ⟨_, rfl⟩ hRest2acc
  have hmarkfree : ∀ s ∈ (w ++ cert).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨b, _, rfl⟩ := hs; cases b <;> decide
  obtain ⟨tout, hRunClean, hTE⟩ :=
    cleanupReposition_run ((w ++ cert).map bitToSymbol) (m - cert.length) hmarkfree
  have ht3 : t3 = tout :=
    RunTo_halt_tape_unique hRunClean ((reachIn_toNTM cleanupReposition _ _ kc).mp hClean).symm
  subst ht3
  have hTapeEq : Tape.TapeEquiv t3 (initTape (w ++ cert)) := by
    rw [← symInitTape_map (w ++ cert)]; exact hTE
  exact (reachAccept_toNTM_TapeEquiv tm hTapeEq).mp hVerifyAcc

/-- **Completeness, content-generalised.** Mirror of `boundedGuessCheck_accepts_of`. -/
theorem boundedGuessCheck_of_gen {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input w : BitString) (m : Nat) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : Tape.TapeEquiv tf
      { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate m Symbol.mark })
    (cert : BitString) (hfit : cert.length ≤ m + 1)
    (hacc : accepts tm (w ++ cert)) :
    nAccepts (boundedGuessCheck Mb tm) input := by
  have hpg : (writeBitsRight cert
        { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
          right := List.replicate m Symbol.mark }).write Symbol.blank
      = { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
          head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } := by
    rw [writeBitsRight_mark_block cert ((w.map bitToSymbol).reverse ++ [Symbol.mark]) m hfit]
    congr 1
    rw [List.map_append, List.reverse_append, List.append_assoc]
  have hmarkfree : ∀ s ∈ (w ++ cert).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨b, _, rfl⟩ := hs; cases b <;> decide
  obtain ⟨tout, hRunClean, hTE⟩ :=
    cleanupReposition_run ((w ++ cert).map bitToSymbol) (m - cert.length) hmarkfree
  have hTapeEq : Tape.TapeEquiv tout (initTape (w ++ cert)) := by
    rw [← symInitTape_map (w ++ cert)]; exact hTE
  have hVerify : ∃ k cf, NTM.reachIn (TM.toNTM tm)
      { state := MachineState.running tm.start, tape := tout } cf k ∧
      cf.state = MachineState.halted HaltState.accept :=
    (reachAccept_toNTM_TapeEquiv tm hTapeEq).mpr hacc
  obtain ⟨Nc, hNc, _⟩ := hRunClean
  have hClean : ∃ k, NTM.reachIn (TM.toNTM cleanupReposition)
      { state := MachineState.running cleanupReposition.start,
        tape := { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                  head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
      { state := MachineState.halted HaltState.accept, tape := tout } k :=
    ⟨Nc, (reachIn_toNTM cleanupReposition _ _ Nc).mpr hNc.symm⟩
  have hGuess : ∃ k, NTM.reachIn ntmGuessBounded
      { state := MachineState.running 0,
        tape := { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                  right := List.replicate m Symbol.mark } }
      { state := MachineState.halted HaltState.accept,
        tape := { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                  head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
      k := by
    have h := nReachAccept_ntmGuessBounded cert
      ((w.map bitToSymbol).reverse ++ [Symbol.mark]) [] m hfit
    rw [List.append_nil] at h
    rw [hpg] at h
    exact ⟨cert.length + 1, h⟩
  obtain ⟨Nm, hNm, _⟩ := hMb
  have hMeasure : ∃ k, NTM.reachIn (TM.toNTM Mb) (NTM.initConfig (TM.toNTM Mb) input)
      { state := MachineState.halted HaltState.accept, tape := tf } k :=
    ⟨Nm, (reachIn_toNTM Mb _ _ Nm).mpr (by exact hNm.symm)⟩
  have hRest2 := nseq_reachAccept_of (TM.toNTM cleanupReposition) (TM.toNTM tm)
    { state := MachineState.running cleanupReposition.start,
      tape := { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
    tout ⟨_, rfl⟩ hClean hVerify
  have hRest1 := nseq_reachAccept_of ntmGuessBounded
    (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
    { state := MachineState.running 0,
      tape := { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                right := List.replicate m Symbol.mark } }
    { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
      head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark }
    ⟨_, rfl⟩ hGuess hRest2
  replace hRest1 := (nReachAccept_TapeEquiv _ _ hTEb).mpr hRest1
  have hTop := nseq_reachAccept_of (TM.toNTM Mb)
    (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
    (NTM.initConfig (TM.toNTM Mb) input) tf
    ⟨_, rfl⟩ hMeasure hRest1
  exact hTop

/-- **The content-generalised `boundedGuessCheck` iff (`B = m+1 ≥ 1`).** The measure
    machine runs on the NTM input `input`, but the budget block carries an ARBITRARY
    content `w`; the NTM then accepts `input` iff some `cert ≤ m+1` makes `tm` accept
    `w ++ cert`. (Take `w = dbl input ++ [f,t]` ⇒ `w ++ cert = encodeSD input cert`.) -/
theorem boundedGuessCheck_iff_gen {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input w : BitString) (m : Nat) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : Tape.TapeEquiv tf
      { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate m Symbol.mark }) :
    nAccepts (boundedGuessCheck Mb tm) input ↔
      ∃ cert : BitString, cert.length ≤ m + 1 ∧ accepts tm (w ++ cert) :=
  ⟨boundedGuessCheck_imp_gen Mb tm input w m tf hMb hTEb,
   fun ⟨cert, hlen, hacc⟩ => boundedGuessCheck_of_gen Mb tm input w m tf hMb hTEb cert hlen hacc⟩

/-- **The `B = 0` corner, content-generalised.** Mirror of `boundedGuessCheck_accepts_iff_zero`. -/
theorem boundedGuessCheck_iff_zero_gen {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input w : BitString) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : Tape.TapeEquiv tf (budgetTapeFor 0 w)) :
    nAccepts (boundedGuessCheck Mb tm) input ↔ accepts tm (w ++ []) := by
  have hmarkfree : ∀ s ∈ (w ++ ([] : BitString)).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨b, _, rfl⟩ := hs; cases b <;> decide
  obtain ⟨tout, hRunClean, hTE⟩ :=
    cleanupReposition_run ((w ++ []).map bitToSymbol) 0 hmarkfree
  have hTapeEq : Tape.TapeEquiv tout (initTape (w ++ [])) := by
    rw [← symInitTape_map (w ++ [])]; exact hTE
  have hpgt : (budgetTapeFor 0 w)
      = { left := ((w ++ []).map bitToSymbol).reverse ++ [Symbol.mark],
          head := Symbol.blank, right := List.replicate 0 Symbol.mark } := by
    simp [budgetTapeFor]
  constructor
  · intro h
    obtain ⟨t1, ⟨k₁, hM1⟩, hRest1acc⟩ :=
      nseq_reachAccept_imp (TM.toNTM Mb)
        (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
        (NTM.initConfig (TM.toNTM Mb) input) ⟨_, rfl⟩ h
    have ht1 : t1 = tf :=
      RunTo_halt_tape_unique hMb ((reachIn_toNTM Mb _ _ k₁).mp hM1).symm
    subst ht1
    replace hRest1acc := (nReachAccept_TapeEquiv _ _ hTEb).mp hRest1acc
    obtain ⟨t2, ⟨kg, hGuess⟩, hRest2acc⟩ :=
      nseq_reachAccept_imp ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
        { state := MachineState.running 0, tape := budgetTapeFor 0 w } ⟨_, rfl⟩ hRest1acc
    have ht2 : t2 = budgetTapeFor 0 w := by
      have := reachIn_ntmGuessBounded_blank_halt_inv
        ((w.map bitToSymbol).reverse ++ [Symbol.mark]) t2 kg (by
          simpa [budgetTapeFor] using hGuess)
      simpa [budgetTapeFor] using this
    subst ht2
    obtain ⟨t3, ⟨kc, hClean⟩, hVerifyAcc⟩ :=
      nseq_reachAccept_imp (TM.toNTM cleanupReposition) (TM.toNTM tm)
        { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 w }
        ⟨_, rfl⟩ hRest2acc
    have ht3 : t3 = tout := by
      apply RunTo_halt_tape_unique hRunClean
      rw [hpgt] at hClean
      exact ((reachIn_toNTM cleanupReposition _ _ kc).mp hClean).symm
    subst ht3
    exact (reachAccept_toNTM_TapeEquiv tm hTapeEq).mp hVerifyAcc
  · intro hacc
    have hGuess : ∃ k, NTM.reachIn ntmGuessBounded
        { state := MachineState.running 0, tape := budgetTapeFor 0 w }
        { state := MachineState.halted HaltState.accept, tape := budgetTapeFor 0 w } k := by
      refine ⟨1, ?_⟩
      have := (reachIn_one ntmGuessBounded _ _).mpr
        (stepRel_ntmGuessBounded_halt (budgetTapeFor 0 w))
      simpa [budgetTapeFor, Tape.write] using this
    have hClean : ∃ k, NTM.reachIn (TM.toNTM cleanupReposition)
        { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 w }
        { state := MachineState.halted HaltState.accept, tape := tout } k := by
      obtain ⟨Nc, hNc, _⟩ := hRunClean
      refine ⟨Nc, (reachIn_toNTM cleanupReposition _ _ Nc).mpr ?_⟩
      rw [hpgt]; exact hNc.symm
    have hVerify : ∃ k cf, NTM.reachIn (TM.toNTM tm)
        { state := MachineState.running tm.start, tape := tout } cf k ∧
        cf.state = MachineState.halted HaltState.accept :=
      (reachAccept_toNTM_TapeEquiv tm hTapeEq).mpr hacc
    obtain ⟨Nm, hNm, _⟩ := hMb
    have hMeasure : ∃ k, NTM.reachIn (TM.toNTM Mb) (NTM.initConfig (TM.toNTM Mb) input)
        { state := MachineState.halted HaltState.accept, tape := tf } k :=
      ⟨Nm, (reachIn_toNTM Mb _ _ Nm).mpr (by exact hNm.symm)⟩
    have hRest2 := nseq_reachAccept_of (TM.toNTM cleanupReposition) (TM.toNTM tm)
      { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 w }
      tout ⟨_, rfl⟩ hClean hVerify
    have hRest1 := nseq_reachAccept_of ntmGuessBounded
      (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
      { state := MachineState.running 0, tape := budgetTapeFor 0 w }
      (budgetTapeFor 0 w) ⟨_, rfl⟩ hGuess hRest2
    replace hRest1 := (nReachAccept_TapeEquiv _ _ hTEb).mpr hRest1
    exact nseq_reachAccept_of (TM.toNTM Mb)
      (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
      (NTM.initConfig (TM.toNTM Mb) input) tf
      ⟨_, rfl⟩ hMeasure hRest1

/-- **Exact-budget content-generalised iff (arbitrary `B`).** Mirror of
    `boundedGuessCheck_accepts_iff_exact` with budget content `w` decoupled from the
    NTM input `input`. -/
theorem boundedGuessCheck_iff_exact_gen {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input w : BitString) (B : Nat) (tf : Tape)
    (hMb : RunTo Mb (initTape input) tf)
    (hTEb : Tape.TapeEquiv tf (budgetTapeFor B w)) :
    nAccepts (boundedGuessCheck Mb tm) input ↔
      ∃ cert : BitString, cert.length ≤ B ∧ accepts tm (w ++ cert) := by
  cases B with
  | zero =>
      rw [boundedGuessCheck_iff_zero_gen Mb tm input w tf hMb hTEb]
      constructor
      · intro hacc; exact ⟨[], Nat.le_refl 0, hacc⟩
      · rintro ⟨cert, hlen, hacc⟩
        obtain rfl : cert = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
        exact hacc
  | succ m =>
      exact boundedGuessCheck_iff_gen Mb tm input w m tf hMb (by simpa [budgetTapeFor] using hTEb)

-- ============================================================================
-- §7e — Route C (cleanest discharge target): NTM = `boundedGuessCheck Mb tm`
-- directly on `input`, with `Mb` measuring on the CLEAN `input` but laying the
-- budget block over CONTENT `w = dbl input ++ [f,t]`. Correctness is the
-- content-generalised iff; the SOLE remaining gadget is `Mb = measureMachine ·
-- reExpand` (one leftward content-doubling `reExpand`; NO halving, NO doubled-input
-- measure, NO outer `dblBuild`/`dblReduce`).
-- ============================================================================

/-- **Route C obligation.** A det. `Mb` that, from the CLEAN `initTape input`,
    measures the fine budget `eval p |input|` but lays it over CONTENT
    `w = dbl input ++ [false,true]` (so `cleanupReposition` reconstructs `w ++ cert
    = encodeSD input cert`), with `boundedGuessCheck Mb tm` poly-time. Dischargeable
    as `measureMachine_polyBounded` (clean measure on `input`) followed by a single
    `reExpand` that re-doubles the budget content `input ↦ dbl input ++ [f,t]`. -/
def DblBudgetMeasure {N : Nat} (tm : TM N) (p : Polynomial) : Prop :=
  ∃ (Nb : Nat) (Mb : TM Nb),
    (∀ input : BitString, ∃ tf : Tape,
        RunTo Mb (initTape input) tf
          ∧ Tape.TapeEquiv tf
              (budgetTapeFor (Polynomial.eval p input.length) (dbl input ++ [false, true])))
      ∧ nPolyTime (boundedGuessCheck Mb tm)

/-- **Backward direction via Route C** (modulo `DblBudgetMeasure`). The cleanest
    realisation: the NTM is `boundedGuessCheck Mb tm` ON `input` directly (no outer
    `dblBuild`); correctness is the content-generalised `boundedGuessCheck_iff_exact_gen`
    with `w = dbl input ++ [f,t]`. -/
theorem inNP_verifier_sd_to_inNP_routeC {L : Problems.Language}
    (h : inNP_verifier_sd L)
    (hdm : ∀ (N : Nat) (tm : TM N) (p : Polynomial), polyTime tm → DblBudgetMeasure tm p) :
    inNP L := by
  obtain ⟨N, tm, p, hpoly, hiff⟩ := h
  obtain ⟨Nb, Mb, hcorrect, hpolytime⟩ := hdm N tm p hpoly
  refine ⟨_, boundedGuessCheck Mb tm, ?_, hpolytime⟩
  intro input
  have hkey : ∀ cert : BitString,
      accepts tm ((dbl input ++ [false, true]) ++ cert) = accepts tm (encodeSD input cert) := by
    intro cert
    rw [show (dbl input ++ [false, true]) ++ cert = encodeSD input cert from
        encode_dblPrefix_eq_encodeSD input cert]
  obtain ⟨tf, hRunTo, hTE⟩ := hcorrect input
  rw [boundedGuessCheck_iff_exact_gen Mb tm input (dbl input ++ [false, true])
        (Polynomial.eval p input.length) tf hRunTo hTE, hiff input]
  simp only [hkey]

/-- **`np_equiv_sd` via Route C.** Full equivalence conditional on `DblBudgetMeasure`
    — the single clean-measure-plus-`reExpand` obligation. -/
theorem np_equiv_sd_routeC {L : Problems.Language}
    (hdm : ∀ (N : Nat) (tm : TM N) (p : Polynomial), polyTime tm → DblBudgetMeasure tm p) :
    inNP L ↔ inNP_verifier_sd L :=
  ⟨inNP_to_verifier_sd, fun h => inNP_verifier_sd_to_inNP_routeC h hdm⟩

-- ============================================================================
-- §8 — discharging `DblBudgetMeasure`: the `reExpand` gadget.
--
-- `reExpand` rewrites the budget tape's CONTENT in place:
-- `budgetTapeFor B input ⇝ budgetTapeFor B (dbl input ++ [false,true])`
-- (head and the `mark^B` budget block untouched; content doubled leftward).
--
-- §8a — mirror infrastructure. The doubling loop (§2–§3) processes content
-- RIGHTWARD with a trailing-blank sentinel; on the budget tape the content
-- sits REVERSED on the LEFT of the head, so the same loop is needed mirrored.
-- A mirrored machine (`mirrorTM`: flip every move) on a mirrored tape
-- (`tmirror`: swap the two side lists) simulates the original step-for-step,
-- so every §1–§4 run/bound lemma transfers verbatim. Crucially
-- `dblLoop_run_gen`'s accumulator `DP` is universally quantified, so the
-- mirrored loop can carry the `[zero, one]` terminator AND the entire budget
-- block above the cursor while it doubles the content below.
-- ============================================================================

/-- Flip a head-move direction (mirror image). -/
def dirFlip : Direction → Direction
  | Direction.left  => Direction.right
  | Direction.right => Direction.left
  | Direction.stay  => Direction.stay

/-- Mirror a tape: swap the two side lists (head fixed). -/
def tmirror (t : Tape) : Tape := ⟨t.right, t.head, t.left⟩

@[simp] theorem tmirror_mk (L : List Symbol) (h : Symbol) (R : List Symbol) :
    tmirror ⟨L, h, R⟩ = ⟨R, h, L⟩ := rfl

/-- Mirror a TM: same states/writes, every move flipped. -/
def mirrorTM {n : Nat} (M : TM n) : TM n where
  start := M.start
  transition := fun q s =>
    let tr := M.transition q s
    { nextState := tr.nextState, write := tr.write, move := dirFlip tr.move }

theorem applyMove_mirror (t : Tape) (d : Direction) :
    applyMove (tmirror t) (dirFlip d) = tmirror (applyMove t d) := by
  obtain ⟨L, h, R⟩ := t
  cases d with
  | left =>
      show (⟨R, h, L⟩ : Tape).moveRight = tmirror (⟨L, h, R⟩ : Tape).moveLeft
      cases L <;> simp [Tape.moveLeft, Tape.moveRight, tmirror]
  | right =>
      show (⟨R, h, L⟩ : Tape).moveLeft = tmirror (⟨L, h, R⟩ : Tape).moveRight
      cases R <;> simp [Tape.moveLeft, Tape.moveRight, tmirror]
  | stay => rfl

/-- One mirrored step simulates one original step. -/
theorem step_mirror {n : Nat} (M : TM n) (c : Config n) :
    step (mirrorTM M) ⟨c.state, tmirror c.tape⟩
      = ⟨(step M c).state, tmirror (step M c).tape⟩ := by
  obtain ⟨st, t⟩ := c
  cases st with
  | halted h => rfl
  | running q =>
      show step (mirrorTM M) ⟨MachineState.running q, tmirror t⟩ = _
      unfold step
      simp only []
      have hread : (tmirror t).read = t.read := rfl
      rw [hread]
      have hwrite : (tmirror t).write (M.transition q t.read).write
          = tmirror (t.write (M.transition q t.read).write) := rfl
      show (⟨(M.transition q t.read).nextState,
          applyMove ((tmirror t).write (M.transition q t.read).write)
            (dirFlip (M.transition q t.read).move)⟩ : Config n) = _
      rw [hwrite, applyMove_mirror]

/-- Mirrored multi-step simulation. -/
theorem steps_mirror {n : Nat} (M : TM n) (c : Config n) (k : Nat) :
    steps (mirrorTM M) ⟨c.state, tmirror c.tape⟩ k
      = ⟨(steps M c k).state, tmirror (steps M c k).tape⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ, steps_succ, ih, step_mirror]

/-- `RunTo` transfers across the mirror. -/
theorem runTo_mirror {n : Nat} {M : TM n} {t tout : Tape} (h : RunTo M t tout) :
    RunTo (mirrorTM M) (tmirror t) (tmirror tout) := by
  obtain ⟨N, hN, hrun⟩ := h
  refine ⟨N, ?_, ?_⟩
  · have hsim := steps_mirror M ⟨MachineState.running M.start, t⟩ N
    rw [hN] at hsim
    exact hsim
  · intro i hi
    obtain ⟨q, hq⟩ := hrun i hi
    have hsim := steps_mirror M ⟨MachineState.running M.start, t⟩ i
    refine ⟨q, ?_⟩
    rw [show (⟨MachineState.running (mirrorTM M).start, tmirror t⟩ : Config n)
        = ⟨MachineState.running M.start, tmirror t⟩ from rfl, hsim]
    exact hq

/-- `RunBounded` transfers across the mirror (same bound — step counts match). -/
theorem runBounded_mirror {n : Nat} {M : TM n} {t tout : Tape} {B : Nat}
    (h : RunBounded M t tout B) :
    RunBounded (mirrorTM M) (tmirror t) (tmirror tout) B := by
  obtain ⟨N, hNB, hN, hrun⟩ := h
  refine ⟨N, hNB, ?_, ?_⟩
  · have hsim := steps_mirror M ⟨MachineState.running M.start, t⟩ N
    rw [hN] at hsim
    exact hsim
  · intro i hi
    obtain ⟨q, hq⟩ := hrun i hi
    have hsim := steps_mirror M ⟨MachineState.running M.start, t⟩ i
    refine ⟨q, ?_⟩
    rw [show (⟨MachineState.running (mirrorTM M).start, tmirror t⟩ : Config n)
        = ⟨MachineState.running M.start, tmirror t⟩ from rfl, hsim]
    exact hq

-- ============================================================================
-- §8b — two walker bricks for `reExpand`'s setup/teardown.
--
-- `walkRightToNonBit`: walk right over bits (`zero`/`one`), halt on the first
-- non-bit cell. On the budget tape the cell right of the content region is the
-- budget head — `mark` when `B ≥ 1` but `blank` when `B = 0` — so the
-- stop-on-`mark` walker alone cannot serve; stop-on-non-bit covers both.
-- `walkLeftToMark_run_chain`: `walkLeftToMark` restated on the downward cell
-- CHAIN `w ++ mark :: L` (head = chain head), which uniformly covers the
-- empty-content case where the head already sits ON the `mark`.
-- ============================================================================

/-- Walk right while reading a bit; halt-accept on the first non-bit cell. -/
def walkRightToNonBit : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.zero => { nextState := MachineState.running ⟨0, by omega⟩,
                       write := Symbol.zero, move := Direction.right }
    | Symbol.one  => { nextState := MachineState.running ⟨0, by omega⟩,
                       write := Symbol.one, move := Direction.right }
    | s => { nextState := MachineState.halted HaltState.accept, write := s, move := Direction.stay }

theorem step_walkRightToNonBit_bit (t : Tape) (hb : t.head = Symbol.zero ∨ t.head = Symbol.one) :
    step walkRightToNonBit ⟨MachineState.running walkRightToNonBit.start, t⟩
      = ⟨MachineState.running walkRightToNonBit.start, t.moveRight⟩ := by
  obtain ⟨L, h, R⟩ := t
  rcases hb with rfl | rfl <;> rfl

theorem step_walkRightToNonBit_stop (t : Tape) (h1 : t.head ≠ Symbol.zero)
    (h2 : t.head ≠ Symbol.one) :
    step walkRightToNonBit ⟨MachineState.running walkRightToNonBit.start, t⟩
      = ⟨MachineState.halted HaltState.accept, t⟩ := by
  obtain ⟨L, h, R⟩ := t
  cases h with
  | zero => exact absurd rfl h1
  | one => exact absurd rfl h2
  | blank => rfl
  | mark => rfl

/-- Exact step count: the walk over the bit-prefix `w` to the non-bit `X` halts at
    `|w| + 1` steps, pushing `w` onto the left list. -/
theorem walkRightToNonBit_steps_exact : ∀ (w : List Symbol) (L R : List Symbol) (X : Symbol),
    (∀ s ∈ w, s = Symbol.zero ∨ s = Symbol.one) → X ≠ Symbol.zero → X ≠ Symbol.one →
    steps walkRightToNonBit
        ⟨MachineState.running walkRightToNonBit.start,
          ⟨L, (w ++ X :: R).headD Symbol.blank, (w ++ X :: R).tail⟩⟩ (w.length + 1)
      = ⟨MachineState.halted HaltState.accept, ⟨w.reverse ++ L, X, R⟩⟩
  | [], L, R, X, _, hX1, hX2 => by
      simp only [List.nil_append, List.headD_cons, List.tail_cons, List.length_nil,
        List.reverse_nil]
      rw [steps_succ, steps_zero, step_walkRightToNonBit_stop ⟨L, X, R⟩ hX1 hX2]
  | a :: w', L, R, X, hw, hX1, hX2 => by
      simp only [List.cons_append, List.headD_cons, List.tail_cons, List.length_cons]
      have ha : a = Symbol.zero ∨ a = Symbol.one := hw a (by simp)
      have hstep1 : steps walkRightToNonBit
          ⟨MachineState.running walkRightToNonBit.start, ⟨L, a, w' ++ X :: R⟩⟩ 1
          = ⟨MachineState.running walkRightToNonBit.start,
              ⟨a :: L, (w' ++ X :: R).headD Symbol.blank, (w' ++ X :: R).tail⟩⟩ := by
        rw [steps_succ, steps_zero, step_walkRightToNonBit_bit ⟨L, a, w' ++ X :: R⟩ ha]
        congr 1
        cases w' <;> simp [Tape.moveRight]
      rw [show w'.length + 1 + 1 = 1 + (w'.length + 1) from by omega, steps_add, hstep1,
        walkRightToNonBit_steps_exact w' (a :: L) R X (fun s hs => hw s (by simp [hs])) hX1 hX2]
      simp [List.reverse_cons, List.append_assoc]

/-- The walk is in a running state at every step before the halt. -/
theorem walkRightToNonBit_running : ∀ (w : List Symbol) (L R : List Symbol) (X : Symbol),
    (∀ s ∈ w, s = Symbol.zero ∨ s = Symbol.one) → X ≠ Symbol.zero → X ≠ Symbol.one →
    ∀ i < w.length + 1, ∃ q,
      (steps walkRightToNonBit
        ⟨MachineState.running walkRightToNonBit.start,
          ⟨L, (w ++ X :: R).headD Symbol.blank, (w ++ X :: R).tail⟩⟩ i).state
        = MachineState.running q
  | [], L, R, X, _, _, _ => by
      intro i hi
      simp only [List.length_nil] at hi
      obtain rfl : i = 0 := by omega
      exact ⟨walkRightToNonBit.start, rfl⟩
  | a :: w', L, R, X, hw, hX1, hX2 => by
      intro i hi
      simp only [List.cons_append, List.headD_cons, List.tail_cons]
      have ha : a = Symbol.zero ∨ a = Symbol.one := hw a (by simp)
      match i with
      | 0 => exact ⟨walkRightToNonBit.start, rfl⟩
      | j + 1 =>
          have hstep1 : steps walkRightToNonBit
              ⟨MachineState.running walkRightToNonBit.start, ⟨L, a, w' ++ X :: R⟩⟩ 1
              = ⟨MachineState.running walkRightToNonBit.start,
                  ⟨a :: L, (w' ++ X :: R).headD Symbol.blank, (w' ++ X :: R).tail⟩⟩ := by
            rw [steps_succ, steps_zero, step_walkRightToNonBit_bit ⟨L, a, w' ++ X :: R⟩ ha]
            congr 1
            cases w' <;> simp [Tape.moveRight]
          rw [show j + 1 = 1 + j from by omega, steps_add, hstep1]
          exact walkRightToNonBit_running w' (a :: L) R X
            (fun s hs => hw s (by simp [hs])) hX1 hX2 j (by simp at hi ⊢; omega)

/-- `walkRightToNonBit` as a `RunTo`. -/
theorem walkRightToNonBit_run (w L R : List Symbol) (X : Symbol)
    (hw : ∀ s ∈ w, s = Symbol.zero ∨ s = Symbol.one)
    (hX1 : X ≠ Symbol.zero) (hX2 : X ≠ Symbol.one) :
    RunTo walkRightToNonBit ⟨L, (w ++ X :: R).headD Symbol.blank, (w ++ X :: R).tail⟩
      ⟨w.reverse ++ L, X, R⟩ :=
  ⟨w.length + 1, walkRightToNonBit_steps_exact w L R X hw hX1 hX2,
   walkRightToNonBit_running w L R X hw hX1 hX2⟩

/-- `walkRightToNonBit` as a `RunBounded` (bound `|w| + 1`). -/
theorem walkRightToNonBit_runBounded (w L R : List Symbol) (X : Symbol)
    (hw : ∀ s ∈ w, s = Symbol.zero ∨ s = Symbol.one)
    (hX1 : X ≠ Symbol.zero) (hX2 : X ≠ Symbol.one) {B : Nat} (hB : w.length + 1 ≤ B) :
    RunBounded walkRightToNonBit ⟨L, (w ++ X :: R).headD Symbol.blank, (w ++ X :: R).tail⟩
      ⟨w.reverse ++ L, X, R⟩ B :=
  ⟨w.length + 1, hB, walkRightToNonBit_steps_exact w L R X hw hX1 hX2,
   walkRightToNonBit_running w L R X hw hX1 hX2⟩

/-- `walkLeftToMark` on the downward chain `w ++ mark :: L` (head = chain head):
    lands on the `mark`, pushing the walked prefix onto the right list. Covers the
    `w = []` case (head already ON the `mark` — immediate halt). -/
theorem walkLeftToMark_run_chain (w L R : List Symbol) (hw : ∀ s ∈ w, s ≠ Symbol.mark) :
    RunTo walkLeftToMark
      ⟨(w ++ Symbol.mark :: L).tail, (w ++ Symbol.mark :: L).headD Symbol.blank, R⟩
      ⟨L, Symbol.mark, w.reverse ++ R⟩ := by
  cases w with
  | nil =>
      simp only [List.nil_append, List.headD_cons, List.tail_cons, List.reverse_nil]
      refine RunTo.ofStep walkLeftToMark ?_
      show step walkLeftToMark ⟨MachineState.running walkLeftToMark.start, ⟨L, Symbol.mark, R⟩⟩ = _
      rfl
  | cons a w' =>
      simp only [List.cons_append, List.headD_cons, List.tail_cons]
      have h := walkLeftToMark_run w' R a L (hw a (by simp)) (fun s hs => hw s (by simp [hs]))
      rw [show w'.reverse ++ a :: R = (a :: w').reverse ++ R from by simp] at h
      exact h

/-- Bounded form of `walkLeftToMark_run_chain` (bound `|w| + 2`). -/
theorem walkLeftToMark_runBounded_chain (w L R : List Symbol)
    (hw : ∀ s ∈ w, s ≠ Symbol.mark) {B : Nat} (hB : w.length + 2 ≤ B) :
    RunBounded walkLeftToMark
      ⟨(w ++ Symbol.mark :: L).tail, (w ++ Symbol.mark :: L).headD Symbol.blank, R⟩
      ⟨L, Symbol.mark, w.reverse ++ R⟩ B := by
  cases w with
  | nil =>
      simp only [List.nil_append, List.headD_cons, List.tail_cons, List.reverse_nil]
      refine ⟨1, by omega, ?_, ?_⟩
      · rw [steps_succ, steps_zero]
        show step walkLeftToMark ⟨MachineState.running walkLeftToMark.start, ⟨L, Symbol.mark, R⟩⟩ = _
        rfl
      · intro i hi
        obtain rfl : i = 0 := by omega
        exact ⟨walkLeftToMark.start, rfl⟩
  | cons a w' =>
      simp only [List.cons_append, List.headD_cons, List.tail_cons]
      have h := walkLeftToMark_runBounded w' R a L (hw a (by simp))
        (fun s hs => hw s (by simp [hs])) (B := B) (by simp at hB ⊢; omega)
      rw [show w'.reverse ++ a :: R = (a :: w').reverse ++ R from by simp] at h
      exact h

-- ============================================================================
-- §8c — the mirrored ripple and the mirrored doubling loop.
--
-- `bubbleDownInsert v`: insert `v` at the head, ripple the blank-free downward
-- chain `w` one cell further down, deposit the terminating blank at the bottom
-- (head ends there, left list `[]`). `reExpLoop`: the §3 doubling loop run
-- mirrored — head on the topmost unprocessed bit, the cursor `mark` one cell
-- ABOVE it, and the (arbitrary!) accumulator `DP` above that; each iteration
-- duplicates the bit below the cursor and advances the cursor down, exiting on
-- the bottom blank sentinel.
-- ============================================================================

/-- Leftward (mirrored) blank-terminated ripple-insert. -/
def bubbleDownInsert (v : Symbol) : TM 4 := mirrorTM (bubbleInsertBlank v)

theorem bubbleDownInsert_run (v : Symbol) (w U : List Symbol)
    (hv : v ≠ Symbol.blank) (hw : ∀ s ∈ w, s ≠ Symbol.blank) :
    RunTo (bubbleDownInsert v)
      ⟨(w ++ [Symbol.blank]).tail, (w ++ [Symbol.blank]).headD Symbol.blank, U⟩
      ⟨[], Symbol.blank, w.reverse ++ v :: U⟩ := by
  have h := runTo_mirror (bubbleInsertBlank_run v w U hv hw)
  simpa [tmirror] using h

theorem bubbleDownInsert_runBounded (v : Symbol) (w U : List Symbol)
    (hv : v ≠ Symbol.blank) (hw : ∀ s ∈ w, s ≠ Symbol.blank) :
    RunBounded (bubbleDownInsert v)
      ⟨(w ++ [Symbol.blank]).tail, (w ++ [Symbol.blank]).headD Symbol.blank, U⟩
      ⟨[], Symbol.blank, w.reverse ++ v :: U⟩ (w.length + 2) := by
  have h := runBounded_mirror (bubbleInsertBlank_runBounded v w U hv hw)
  simpa [tmirror] using h

/-- The mirrored doubling loop. -/
def reExpLoop : TM (1 + (4 + (1 + (6 + (6 + 1)))) + (4 + (1 + (6 + (6 + 1))))) :=
  mirrorTM dblLoop

/-- **Mirrored loop run.** From head on the topmost bit of `rem` (cursor `mark` one
    cell above, accumulator `DP` above that, blank sentinel below `rem`), double
    every bit of `rem` downward; end on the bottom blank with the doubled content
    below the cursor-mark, all under the untouched `DP`. -/
theorem reExpLoop_run (DP rem : List Symbol)
    (hrem : ∀ s ∈ rem, s = Symbol.zero ∨ s = Symbol.one) :
    RunTo reExpLoop
      ⟨(rem ++ [Symbol.blank]).tail, (rem ++ [Symbol.blank]).headD Symbol.blank,
        Symbol.mark :: DP⟩
      ⟨[], Symbol.blank, Symbol.mark :: (dblSyms rem).reverse ++ DP⟩ := by
  have h := runTo_mirror (dblLoop_run_gen DP rem hrem)
  simpa [tmirror, dblStart] using h

theorem reExpLoop_runBounded (DP rem : List Symbol)
    (hrem : ∀ s ∈ rem, s = Symbol.zero ∨ s = Symbol.one) (B : Nat)
    (hB : 2 * rem.length + 15 ≤ B) :
    RunBounded reExpLoop
      ⟨(rem ++ [Symbol.blank]).tail, (rem ++ [Symbol.blank]).headD Symbol.blank,
        Symbol.mark :: DP⟩
      ⟨[], Symbol.blank, Symbol.mark :: (dblSyms rem).reverse ++ DP⟩ (rem.length * B + 1) := by
  have h := runBounded_mirror (dblLoop_runBounded DP rem hrem B hB)
  simpa [tmirror, dblStart] using h

-- ============================================================================
-- §8d — `reExpand` setup and teardown.
--
-- Setup (from `budgetTapeFor`'s layout `⟨RInput ++ [mark], bh, R⟩`): walk down to
-- the bottom separator `mark`, ERASE it (turning the region below the content
-- into the loop's blank sentinel — this is what makes `input = []` a regular
-- case), then ripple-insert `mark` (the cursor), `zero`, `one` at the cell just
-- below the budget head — leaving, going up: content, cursor, `zero`, `one`,
-- budget. Park the head on the topmost content bit. Teardown (after the loop):
-- two steps up past the relocated cursor-mark (the new bottom separator), then
-- walk up over the doubled content + `[zero, one]` terminator back onto the
-- budget head. Both are uniform in `input` (including `[]`).
-- ============================================================================

/-- `reExpand` setup: erase the bottom separator, insert cursor + `[false,true]`
    terminator below the budget head, park on the topmost content bit. -/
def reExpSetup : TM (1 + (1 + (1 + (1 + (1 + (1 + (4 + (1 + (1 + (4 + (1 + (1 + (1 +
    (4 + (1 + (1 + 1)))))))))))))))) :=
  seq moveLeftOnce
    (seq walkLeftToMark
      (seq (writeAndHalt Symbol.blank Direction.stay)
        (seq moveRightOnce
          (seq walkRightToNonBit
            (seq moveLeftOnce
              (seq (bubbleDownInsert Symbol.mark)
                (seq moveRightOnce
                  (seq walkRightToNonBit
                    (seq (bubbleDownInsert Symbol.zero)
                      (seq moveRightOnce
                        (seq walkRightToNonBit
                          (seq moveRightOnce
                            (seq (bubbleDownInsert Symbol.one)
                              (seq moveRightOnce
                                (seq walkRightToNonBit moveLeftOnce)))))))))))))))

/-- `reExpand` teardown: from the loop-exit config, step past the new bottom
    separator and walk up over the doubled content onto the budget head. -/
def reExpTeardown : TM (1 + (1 + 1)) :=
  seq moveRightOnce (seq moveRightOnce walkRightToNonBit)

theorem reExpTeardown_run (DS R : List Symbol) (bh : Symbol)
    (hDS : ∀ s ∈ DS, s = Symbol.zero ∨ s = Symbol.one)
    (hbh1 : bh ≠ Symbol.zero) (hbh2 : bh ≠ Symbol.one) :
    RunTo reExpTeardown ⟨[], Symbol.blank, Symbol.mark :: (DS ++ bh :: R)⟩
      ⟨DS.reverse ++ [Symbol.mark, Symbol.blank], bh, R⟩ := by
  have s1 : RunTo moveRightOnce ⟨[], Symbol.blank, Symbol.mark :: (DS ++ bh :: R)⟩
      ⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.blank, Symbol.mark :: (DS ++ bh :: R)⟩
      rwa [show (⟨[], Symbol.blank, Symbol.mark :: (DS ++ bh :: R)⟩ : Tape).moveRight
          = ⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩ from by simp [Tape.moveRight]] at this)
  have s2 : RunTo moveRightOnce ⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩
      ⟨[Symbol.mark, Symbol.blank], (DS ++ bh :: R).headD Symbol.blank, (DS ++ bh :: R).tail⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩
      rwa [show (⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩ : Tape).moveRight
          = ⟨[Symbol.mark, Symbol.blank], (DS ++ bh :: R).headD Symbol.blank,
              (DS ++ bh :: R).tail⟩ from by cases DS <;> simp [Tape.moveRight]] at this)
  have s3 : RunTo walkRightToNonBit
      ⟨[Symbol.mark, Symbol.blank], (DS ++ bh :: R).headD Symbol.blank, (DS ++ bh :: R).tail⟩
      ⟨DS.reverse ++ [Symbol.mark, Symbol.blank], bh, R⟩ :=
    walkRightToNonBit_run DS [Symbol.mark, Symbol.blank] R bh hDS hbh1 hbh2
  exact RunTo.seq s1 (RunTo.seq s2 s3)

theorem reExpTeardown_runBounded (DS R : List Symbol) (bh : Symbol)
    (hDS : ∀ s ∈ DS, s = Symbol.zero ∨ s = Symbol.one)
    (hbh1 : bh ≠ Symbol.zero) (hbh2 : bh ≠ Symbol.one) :
    RunBounded reExpTeardown ⟨[], Symbol.blank, Symbol.mark :: (DS ++ bh :: R)⟩
      ⟨DS.reverse ++ [Symbol.mark, Symbol.blank], bh, R⟩ (DS.length + 3) := by
  have s1 : RunBounded moveRightOnce ⟨[], Symbol.blank, Symbol.mark :: (DS ++ bh :: R)⟩
      ⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded ⟨[], Symbol.blank, Symbol.mark :: (DS ++ bh :: R)⟩
    rwa [show (⟨[], Symbol.blank, Symbol.mark :: (DS ++ bh :: R)⟩ : Tape).moveRight
        = ⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩ from by simp [Tape.moveRight]] at h
  have s2 : RunBounded moveRightOnce ⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩
      ⟨[Symbol.mark, Symbol.blank], (DS ++ bh :: R).headD Symbol.blank, (DS ++ bh :: R).tail⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded ⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩
    rwa [show (⟨[Symbol.blank], Symbol.mark, DS ++ bh :: R⟩ : Tape).moveRight
        = ⟨[Symbol.mark, Symbol.blank], (DS ++ bh :: R).headD Symbol.blank,
            (DS ++ bh :: R).tail⟩ from by cases DS <;> simp [Tape.moveRight]] at h
  have s3 : RunBounded walkRightToNonBit
      ⟨[Symbol.mark, Symbol.blank], (DS ++ bh :: R).headD Symbol.blank, (DS ++ bh :: R).tail⟩
      ⟨DS.reverse ++ [Symbol.mark, Symbol.blank], bh, R⟩ (DS.length + 1) :=
    walkRightToNonBit_runBounded DS [Symbol.mark, Symbol.blank] R bh hDS hbh1 hbh2
      (Nat.le_refl _)
  have hcomp := seq_runBounded_compose _ _ _ _ _ _ _ s1
    (seq_runBounded_compose _ _ _ _ _ _ _ s2 s3)
  exact runBounded_mono (by omega) hcomp

/-- `moveLeft` on a tape whose left list ends in a sentinel, in chain form. -/
theorem moveLeft_chain (A : List Symbol) (x h : Symbol) (R' : List Symbol) :
    (⟨A ++ [x], h, R'⟩ : Tape).moveLeft
      = ⟨(A ++ [x]).tail, (A ++ [x]).headD Symbol.blank, h :: R'⟩ := by
  cases A <;> simp [Tape.moveLeft]

/-- `moveRight` onto a nonempty (chain-form) right list. -/
theorem moveRight_chain (L' : List Symbol) (h : Symbol) (w : List Symbol) (X : Symbol)
    (R'' : List Symbol) :
    (⟨L', h, w ++ X :: R''⟩ : Tape).moveRight
      = ⟨h :: L', (w ++ X :: R'').headD Symbol.blank, (w ++ X :: R'').tail⟩ := by
  cases w <;> simp [Tape.moveRight]

/-- **`reExpSetup` run** (uniform in `input`, including `[]`). From the
    `budgetTapeFor`-shaped tape `⟨MI.reverse ++ [mark], bh, R⟩` (`MI` = the input
    symbols; `bh` the budget head, any non-bit) to the mirrored loop-start: head on
    the topmost content bit (or the blank sentinel when `input = []`), with
    `mark(cursor) :: zero :: one :: bh :: R` above. -/
theorem reExpSetup_run (input : BitString) (bh : Symbol) (R : List Symbol)
    (hbh1 : bh ≠ Symbol.zero) (hbh2 : bh ≠ Symbol.one) :
    RunTo reExpSetup ⟨(input.map bitToSymbol).reverse ++ [Symbol.mark], bh, R⟩
      ⟨((input.map bitToSymbol).reverse ++ [Symbol.blank]).tail,
        ((input.map bitToSymbol).reverse ++ [Symbol.blank]).headD Symbol.blank,
        Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩ := by
  obtain ⟨MI, hMI⟩ : ∃ MI, MI = input.map bitToSymbol := ⟨_, rfl⟩
  rw [← hMI]
  have hMIbits : ∀ s ∈ MI, s = Symbol.zero ∨ s = Symbol.one := by
    intro s hs; rw [hMI] at hs; exact map_bitToSymbol_bit input s hs
  have hMIb : ∀ s ∈ MI, s ≠ Symbol.blank := by
    intro s hs; rcases hMIbits s hs with h | h <;> rw [h] <;> decide
  have hMIm : ∀ s ∈ MI, s ≠ Symbol.mark := by
    intro s hs; rcases hMIbits s hs with h | h <;> rw [h] <;> decide
  have hRIb : ∀ s ∈ MI.reverse, s ≠ Symbol.blank := fun s hs => hMIb s (List.mem_reverse.1 hs)
  have hRIm : ∀ s ∈ MI.reverse, s ≠ Symbol.mark := fun s hs => hMIm s (List.mem_reverse.1 hs)
  -- s1: step off the budget head onto the topmost content cell
  have s1 : RunTo moveLeftOnce ⟨MI.reverse ++ [Symbol.mark], bh, R⟩
      ⟨(MI.reverse ++ [Symbol.mark]).tail, (MI.reverse ++ [Symbol.mark]).headD Symbol.blank,
        bh :: R⟩ :=
    RunTo.ofStep moveLeftOnce (by
      have := step_moveLeftOnce ⟨MI.reverse ++ [Symbol.mark], bh, R⟩
      rwa [moveLeft_chain] at this)
  -- s2: walk down to the bottom separator mark
  have s2 : RunTo walkLeftToMark
      ⟨(MI.reverse ++ [Symbol.mark]).tail, (MI.reverse ++ [Symbol.mark]).headD Symbol.blank,
        bh :: R⟩
      ⟨[], Symbol.mark, MI ++ bh :: R⟩ := by
    have h := walkLeftToMark_run_chain MI.reverse [] (bh :: R) hRIm
    rwa [show MI.reverse ++ Symbol.mark :: [] = MI.reverse ++ [Symbol.mark] from rfl,
      List.reverse_reverse] at h
  -- s3: ERASE the bottom separator (creating the blank sentinel)
  have s3 : RunTo (writeAndHalt Symbol.blank Direction.stay) ⟨[], Symbol.mark, MI ++ bh :: R⟩
      ⟨[], Symbol.blank, MI ++ bh :: R⟩ :=
    RunTo.ofStep (writeAndHalt Symbol.blank Direction.stay) (by
      have := step_writeAndHalt Symbol.blank Direction.stay ⟨[], Symbol.mark, MI ++ bh :: R⟩
      rwa [show applyMove ((⟨[], Symbol.mark, MI ++ bh :: R⟩ : Tape).write Symbol.blank)
          Direction.stay = ⟨[], Symbol.blank, MI ++ bh :: R⟩ from by
        simp [Tape.write, applyMove]] at this)
  -- s4/s5: return to the budget head
  have s4 : RunTo moveRightOnce ⟨[], Symbol.blank, MI ++ bh :: R⟩
      ⟨[Symbol.blank], (MI ++ bh :: R).headD Symbol.blank, (MI ++ bh :: R).tail⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.blank, MI ++ bh :: R⟩
      rwa [moveRight_chain] at this)
  have s5 : RunTo walkRightToNonBit
      ⟨[Symbol.blank], (MI ++ bh :: R).headD Symbol.blank, (MI ++ bh :: R).tail⟩
      ⟨MI.reverse ++ [Symbol.blank], bh, R⟩ :=
    walkRightToNonBit_run MI [Symbol.blank] R bh hMIbits hbh1 hbh2
  -- s6/s7: insert the cursor mark just below the budget head
  have s6 : RunTo moveLeftOnce ⟨MI.reverse ++ [Symbol.blank], bh, R⟩
      ⟨(MI.reverse ++ [Symbol.blank]).tail, (MI.reverse ++ [Symbol.blank]).headD Symbol.blank,
        bh :: R⟩ :=
    RunTo.ofStep moveLeftOnce (by
      have := step_moveLeftOnce ⟨MI.reverse ++ [Symbol.blank], bh, R⟩
      rwa [moveLeft_chain] at this)
  have s7 : RunTo (bubbleDownInsert Symbol.mark)
      ⟨(MI.reverse ++ [Symbol.blank]).tail, (MI.reverse ++ [Symbol.blank]).headD Symbol.blank,
        bh :: R⟩
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: bh :: R⟩ := by
    have h := bubbleDownInsert_run Symbol.mark MI.reverse (bh :: R) (by decide) hRIb
    rwa [List.reverse_reverse] at h
  -- s8/s9: back up to the cursor
  have s8 : RunTo moveRightOnce ⟨[], Symbol.blank, MI ++ Symbol.mark :: bh :: R⟩
      ⟨[Symbol.blank], (MI ++ Symbol.mark :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: bh :: R).tail⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.blank, MI ++ Symbol.mark :: bh :: R⟩
      rwa [moveRight_chain] at this)
  have s9 : RunTo walkRightToNonBit
      ⟨[Symbol.blank], (MI ++ Symbol.mark :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: bh :: R).tail⟩
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, bh :: R⟩ :=
    walkRightToNonBit_run MI [Symbol.blank] (bh :: R) Symbol.mark hMIbits (by decide) (by decide)
  -- s10: insert `zero` at the cursor's cell (pushing the cursor down)
  have s10 : RunTo (bubbleDownInsert Symbol.zero)
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, bh :: R⟩
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: bh :: R⟩ := by
    have hwb : ∀ s ∈ Symbol.mark :: MI.reverse, s ≠ Symbol.blank := by
      intro s hs; rcases List.mem_cons.1 hs with h | h
      · rw [h]; decide
      · exact hRIb s h
    have h := bubbleDownInsert_run Symbol.zero (Symbol.mark :: MI.reverse) (bh :: R)
      (by decide) hwb
    rwa [show ((Symbol.mark :: MI.reverse) ++ [Symbol.blank]).tail
          = MI.reverse ++ [Symbol.blank] from rfl,
      show ((Symbol.mark :: MI.reverse) ++ [Symbol.blank]).headD Symbol.blank
          = Symbol.mark from rfl,
      show (Symbol.mark :: MI.reverse).reverse ++ Symbol.zero :: bh :: R
          = MI ++ Symbol.mark :: Symbol.zero :: bh :: R from by
        simp [List.reverse_cons, List.append_assoc]] at h
  -- s11/s12/s13: back up to the cursor, then one step up onto the `zero`
  have s11 : RunTo moveRightOnce ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: bh :: R⟩
      ⟨[Symbol.blank], (MI ++ Symbol.mark :: Symbol.zero :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: Symbol.zero :: bh :: R).tail⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: bh :: R⟩
      rwa [moveRight_chain] at this)
  have s12 : RunTo walkRightToNonBit
      ⟨[Symbol.blank], (MI ++ Symbol.mark :: Symbol.zero :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: Symbol.zero :: bh :: R).tail⟩
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: bh :: R⟩ :=
    walkRightToNonBit_run MI [Symbol.blank] (Symbol.zero :: bh :: R) Symbol.mark hMIbits
      (by decide) (by decide)
  have s13 : RunTo moveRightOnce ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: bh :: R⟩
      ⟨Symbol.mark :: (MI.reverse ++ [Symbol.blank]), Symbol.zero, bh :: R⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: bh :: R⟩
      rwa [show (⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: bh :: R⟩ : Tape).moveRight
          = ⟨Symbol.mark :: (MI.reverse ++ [Symbol.blank]), Symbol.zero, bh :: R⟩ from by
        simp [Tape.moveRight]] at this)
  -- s14: insert `one` at the `zero`'s cell (pushing `zero` and the cursor down)
  have s14 : RunTo (bubbleDownInsert Symbol.one)
      ⟨Symbol.mark :: (MI.reverse ++ [Symbol.blank]), Symbol.zero, bh :: R⟩
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩ := by
    have hwb : ∀ s ∈ Symbol.zero :: Symbol.mark :: MI.reverse, s ≠ Symbol.blank := by
      intro s hs; rcases List.mem_cons.1 hs with h | h
      · rw [h]; decide
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · exact hRIb s h
    have h := bubbleDownInsert_run Symbol.one (Symbol.zero :: Symbol.mark :: MI.reverse)
      (bh :: R) (by decide) hwb
    rwa [show ((Symbol.zero :: Symbol.mark :: MI.reverse) ++ [Symbol.blank]).tail
          = Symbol.mark :: (MI.reverse ++ [Symbol.blank]) from rfl,
      show ((Symbol.zero :: Symbol.mark :: MI.reverse) ++ [Symbol.blank]).headD Symbol.blank
          = Symbol.zero from rfl,
      show (Symbol.zero :: Symbol.mark :: MI.reverse).reverse ++ Symbol.one :: bh :: R
          = MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R from by
        simp [List.reverse_cons, List.append_assoc]] at h
  -- s15/s16/s17: park the head on the topmost content bit (below the cursor)
  have s15 : RunTo moveRightOnce
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩
      ⟨[Symbol.blank],
        (MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R).tail⟩ :=
    RunTo.ofStep moveRightOnce (by
      have := step_moveRightOnce
        ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩
      rwa [moveRight_chain] at this)
  have s16 : RunTo walkRightToNonBit
      ⟨[Symbol.blank],
        (MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R).tail⟩
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: Symbol.one :: bh :: R⟩ :=
    walkRightToNonBit_run MI [Symbol.blank] (Symbol.zero :: Symbol.one :: bh :: R) Symbol.mark
      hMIbits (by decide) (by decide)
  have s17 : RunTo moveLeftOnce
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: Symbol.one :: bh :: R⟩
      ⟨(MI.reverse ++ [Symbol.blank]).tail, (MI.reverse ++ [Symbol.blank]).headD Symbol.blank,
        Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩ :=
    RunTo.ofStep moveLeftOnce (by
      have := step_moveLeftOnce
        ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: Symbol.one :: bh :: R⟩
      rwa [moveLeft_chain] at this)
  exact RunTo.seq s1 (RunTo.seq s2 (RunTo.seq s3 (RunTo.seq s4 (RunTo.seq s5 (RunTo.seq s6
    (RunTo.seq s7 (RunTo.seq s8 (RunTo.seq s9 (RunTo.seq s10 (RunTo.seq s11 (RunTo.seq s12
      (RunTo.seq s13 (RunTo.seq s14 (RunTo.seq s15 (RunTo.seq s16 s17)))))))))))))))

-- ============================================================================
-- §8e — `reExpand` = setup · mirrored loop · teardown, and its correctness:
-- on `budgetTapeFor B input` it reaches (≈, one stray bottom blank) the tape
-- `budgetTapeFor B (dbl input ++ [false,true])`.
-- ============================================================================

/-- The budget-content re-doubling TM. -/
def reExpand : TM ((1 + (1 + (1 + (1 + (1 + (1 + (4 + (1 + (1 + (4 + (1 + (1 + (1 +
    (4 + (1 + (1 + 1))))))))))))))))
    + ((1 + (4 + (1 + (6 + (6 + 1)))) + (4 + (1 + (6 + (6 + 1))))) + (1 + (1 + 1)))) :=
  seq reExpSetup (seq reExpLoop reExpTeardown)

/-- `dblSyms` commutes with `reverse` (the duplicated pairs are palindromic). -/
theorem dblSyms_reverse (l : List Symbol) : dblSyms l.reverse = (dblSyms l).reverse := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [show dblSyms (x :: xs) = x :: x :: dblSyms xs from rfl, List.reverse_cons, dblSyms,
        List.flatMap_append, ← dblSyms, ← dblSyms, ih]
      simp [dblSyms]

/-- **`reExpand` full run** (uniform in `input`): from the `budgetTapeFor B input`
    layout to the `budgetTapeFor B (dbl input ++ [false,true])` layout with one
    stray blank below the bottom separator. -/
theorem reExpand_run (input : BitString) (bh : Symbol) (R : List Symbol)
    (hbh1 : bh ≠ Symbol.zero) (hbh2 : bh ≠ Symbol.one) :
    RunTo reExpand ⟨(input.map bitToSymbol).reverse ++ [Symbol.mark], bh, R⟩
      ⟨Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
          ++ [Symbol.mark, Symbol.blank]), bh, R⟩ := by
  obtain ⟨MI, hMI⟩ : ∃ MI, MI = input.map bitToSymbol := ⟨_, rfl⟩
  rw [← hMI]
  have hMIbits : ∀ s ∈ MI, s = Symbol.zero ∨ s = Symbol.one := by
    intro s hs; rw [hMI] at hs; exact map_bitToSymbol_bit input s hs
  have hRIbits : ∀ s ∈ MI.reverse, s = Symbol.zero ∨ s = Symbol.one :=
    fun s hs => hMIbits s (List.mem_reverse.1 hs)
  have hsetup := reExpSetup_run input bh R hbh1 hbh2
  rw [← hMI] at hsetup
  have hloop := reExpLoop_run (Symbol.zero :: Symbol.one :: bh :: R) MI.reverse hRIbits
  have hDSbits : ∀ s ∈ (dblSyms MI.reverse).reverse ++ [Symbol.zero, Symbol.one],
      s = Symbol.zero ∨ s = Symbol.one := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.mem_reverse, dblSyms, List.mem_flatMap] at h
      obtain ⟨x, hx, hsx⟩ := h
      have hxb := hRIbits x hx
      rcases List.mem_cons.1 hsx with h' | h'
      · rw [h']; exact hxb
      · rcases List.mem_cons.1 h' with h' | h'
        · rw [h']; exact hxb
        · simp at h'
    · rcases List.mem_cons.1 h with h' | h'
      · left; exact h'
      · rcases List.mem_cons.1 h' with h' | h'
        · right; exact h'
        · simp at h'
  have hteardown := reExpTeardown_run ((dblSyms MI.reverse).reverse ++ [Symbol.zero, Symbol.one])
    R bh hDSbits hbh1 hbh2
  rw [show ((dblSyms MI.reverse).reverse ++ [Symbol.zero, Symbol.one]) ++ bh :: R
      = (dblSyms MI.reverse).reverse ++ Symbol.zero :: Symbol.one :: bh :: R from by
    simp [List.append_assoc]] at hteardown
  have hfin : ((dblSyms MI.reverse).reverse ++ [Symbol.zero, Symbol.one]).reverse
      ++ [Symbol.mark, Symbol.blank]
      = Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
          ++ [Symbol.mark, Symbol.blank]) := by
    rw [List.reverse_append, List.reverse_reverse]
    rw [show dblSyms MI.reverse = ((dbl input).map bitToSymbol).reverse from by
      rw [dblSyms_reverse, hMI, dblSyms_map]]
    simp
  rw [hfin] at hteardown
  exact RunTo.seq hsetup (RunTo.seq hloop hteardown)

/-- **`reExpand` discharges the Route C tape obligation**: from `budgetTapeFor B input`
    it halts on a tape `TapeEquiv` to `budgetTapeFor B (dbl input ++ [false, true])`. -/
theorem reExpand_run_budget (input : BitString) (B : Nat) :
    ∃ tf, RunTo reExpand (budgetTapeFor B input) tf ∧
      Tape.TapeEquiv tf (budgetTapeFor B (dbl input ++ [false, true])) := by
  have hTE : Tape.TapeEquiv
      ⟨Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
          ++ [Symbol.mark, Symbol.blank]), Symbol.blank, ([] : List Symbol)⟩
      ⟨Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
          ++ [Symbol.mark]), Symbol.blank, ([] : List Symbol)⟩ := by
    refine ⟨rfl, ?_, Tape.ListEquiv.refl _⟩
    rw [show Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
          ++ [Symbol.mark, Symbol.blank])
        = (Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
          ++ [Symbol.mark])) ++ [Symbol.blank] from by simp]
    exact listEquiv_append_blank _
  have hleft : ((dbl input ++ [false, true]).map bitToSymbol).reverse
      = Symbol.one :: Symbol.zero :: ((dbl input).map bitToSymbol).reverse := by
    rw [List.map_append, List.reverse_append]
    rfl
  cases B with
  | zero =>
      refine ⟨_, reExpand_run input Symbol.blank [] (by decide) (by decide), ?_⟩
      show Tape.TapeEquiv _ (budgetTapeFor 0 (dbl input ++ [false, true]))
      rw [show budgetTapeFor 0 (dbl input ++ [false, true])
          = ⟨((dbl input ++ [false, true]).map bitToSymbol).reverse ++ [Symbol.mark],
              Symbol.blank, []⟩ from rfl, hleft]
      exact hTE
  | succ m =>
      refine ⟨_, reExpand_run input Symbol.mark (List.replicate m Symbol.mark)
        (by decide) (by decide), ?_⟩
      show Tape.TapeEquiv _ (budgetTapeFor (m + 1) (dbl input ++ [false, true]))
      rw [show budgetTapeFor (m + 1) (dbl input ++ [false, true])
          = ⟨((dbl input ++ [false, true]).map bitToSymbol).reverse ++ [Symbol.mark],
              Symbol.mark, List.replicate m Symbol.mark⟩ from rfl, hleft]
      refine ⟨rfl, ?_, Tape.ListEquiv.refl _⟩
      rw [show Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
            ++ [Symbol.mark, Symbol.blank])
          = (Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
            ++ [Symbol.mark])) ++ [Symbol.blank] from by simp]
      exact listEquiv_append_blank _

-- ============================================================================
-- §8f — `reExpand` step bound: setup `≤ 7n+25`, loop `≤ n(2n+15)+1`,
-- teardown `≤ 2n+5` ⇒ total `≤ 2n² + 24n + 31` (`n = |input|`), independent of
-- the budget `B` (the head never enters the budget block).
-- ============================================================================

/-- `reExpSetup` step bound (`8n + 24`). -/
theorem reExpSetup_runBounded (input : BitString) (bh : Symbol) (R : List Symbol)
    (hbh1 : bh ≠ Symbol.zero) (hbh2 : bh ≠ Symbol.one) :
    RunBounded reExpSetup ⟨(input.map bitToSymbol).reverse ++ [Symbol.mark], bh, R⟩
      ⟨((input.map bitToSymbol).reverse ++ [Symbol.blank]).tail,
        ((input.map bitToSymbol).reverse ++ [Symbol.blank]).headD Symbol.blank,
        Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩
      (8 * input.length + 24) := by
  obtain ⟨MI, hMI⟩ : ∃ MI, MI = input.map bitToSymbol := ⟨_, rfl⟩
  rw [← hMI]
  have hMIlen : MI.length = input.length := by rw [hMI, List.length_map]
  have hMIbits : ∀ s ∈ MI, s = Symbol.zero ∨ s = Symbol.one := by
    intro s hs; rw [hMI] at hs; exact map_bitToSymbol_bit input s hs
  have hMIb : ∀ s ∈ MI, s ≠ Symbol.blank := by
    intro s hs; rcases hMIbits s hs with h | h <;> rw [h] <;> decide
  have hMIm : ∀ s ∈ MI, s ≠ Symbol.mark := by
    intro s hs; rcases hMIbits s hs with h | h <;> rw [h] <;> decide
  have hRIb : ∀ s ∈ MI.reverse, s ≠ Symbol.blank := fun s hs => hMIb s (List.mem_reverse.1 hs)
  have hRIm : ∀ s ∈ MI.reverse, s ≠ Symbol.mark := fun s hs => hMIm s (List.mem_reverse.1 hs)
  have hRIlen : MI.reverse.length = MI.length := List.length_reverse
  have s1 : RunBounded moveLeftOnce ⟨MI.reverse ++ [Symbol.mark], bh, R⟩
      ⟨(MI.reverse ++ [Symbol.mark]).tail, (MI.reverse ++ [Symbol.mark]).headD Symbol.blank,
        bh :: R⟩ 1 := by
    have h := PNP.Complexity.moveLeftOnce_runBounded ⟨MI.reverse ++ [Symbol.mark], bh, R⟩
    rwa [moveLeft_chain] at h
  have s2 : RunBounded walkLeftToMark
      ⟨(MI.reverse ++ [Symbol.mark]).tail, (MI.reverse ++ [Symbol.mark]).headD Symbol.blank,
        bh :: R⟩
      ⟨[], Symbol.mark, MI ++ bh :: R⟩ (MI.length + 2) := by
    have h := walkLeftToMark_runBounded_chain MI.reverse [] (bh :: R) hRIm
      (B := MI.length + 2) (by simp only [List.length_reverse]; omega)
    rwa [show MI.reverse ++ Symbol.mark :: [] = MI.reverse ++ [Symbol.mark] from rfl,
      List.reverse_reverse] at h
  have s3 : RunBounded (writeAndHalt Symbol.blank Direction.stay) ⟨[], Symbol.mark, MI ++ bh :: R⟩
      ⟨[], Symbol.blank, MI ++ bh :: R⟩ 1 := by
    have h := PNP.Complexity.writeAndHalt_runBounded Symbol.blank Direction.stay
      ⟨[], Symbol.mark, MI ++ bh :: R⟩
    rwa [show applyMove ((⟨[], Symbol.mark, MI ++ bh :: R⟩ : Tape).write Symbol.blank)
        Direction.stay = ⟨[], Symbol.blank, MI ++ bh :: R⟩ from by
      simp [Tape.write, applyMove]] at h
  have s4 : RunBounded moveRightOnce ⟨[], Symbol.blank, MI ++ bh :: R⟩
      ⟨[Symbol.blank], (MI ++ bh :: R).headD Symbol.blank, (MI ++ bh :: R).tail⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded ⟨[], Symbol.blank, MI ++ bh :: R⟩
    rwa [moveRight_chain] at h
  have s5 : RunBounded walkRightToNonBit
      ⟨[Symbol.blank], (MI ++ bh :: R).headD Symbol.blank, (MI ++ bh :: R).tail⟩
      ⟨MI.reverse ++ [Symbol.blank], bh, R⟩ (MI.length + 1) :=
    walkRightToNonBit_runBounded MI [Symbol.blank] R bh hMIbits hbh1 hbh2 (Nat.le_refl _)
  have s6 : RunBounded moveLeftOnce ⟨MI.reverse ++ [Symbol.blank], bh, R⟩
      ⟨(MI.reverse ++ [Symbol.blank]).tail, (MI.reverse ++ [Symbol.blank]).headD Symbol.blank,
        bh :: R⟩ 1 := by
    have h := PNP.Complexity.moveLeftOnce_runBounded ⟨MI.reverse ++ [Symbol.blank], bh, R⟩
    rwa [moveLeft_chain] at h
  have s7 : RunBounded (bubbleDownInsert Symbol.mark)
      ⟨(MI.reverse ++ [Symbol.blank]).tail, (MI.reverse ++ [Symbol.blank]).headD Symbol.blank,
        bh :: R⟩
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: bh :: R⟩ (MI.length + 2) := by
    have h := bubbleDownInsert_runBounded Symbol.mark MI.reverse (bh :: R) (by decide) hRIb
    rw [List.reverse_reverse] at h
    exact runBounded_mono (by simp only [List.length_reverse]; omega) h
  have s8 : RunBounded moveRightOnce ⟨[], Symbol.blank, MI ++ Symbol.mark :: bh :: R⟩
      ⟨[Symbol.blank], (MI ++ Symbol.mark :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: bh :: R).tail⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded ⟨[], Symbol.blank, MI ++ Symbol.mark :: bh :: R⟩
    rwa [moveRight_chain] at h
  have s9 : RunBounded walkRightToNonBit
      ⟨[Symbol.blank], (MI ++ Symbol.mark :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: bh :: R).tail⟩
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, bh :: R⟩ (MI.length + 1) :=
    walkRightToNonBit_runBounded MI [Symbol.blank] (bh :: R) Symbol.mark hMIbits
      (by decide) (by decide) (Nat.le_refl _)
  have s10 : RunBounded (bubbleDownInsert Symbol.zero)
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, bh :: R⟩
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: bh :: R⟩ (MI.length + 3) := by
    have hwb : ∀ s ∈ Symbol.mark :: MI.reverse, s ≠ Symbol.blank := by
      intro s hs; rcases List.mem_cons.1 hs with h | h
      · rw [h]; decide
      · exact hRIb s h
    have h := bubbleDownInsert_runBounded Symbol.zero (Symbol.mark :: MI.reverse) (bh :: R)
      (by decide) hwb
    rw [show ((Symbol.mark :: MI.reverse) ++ [Symbol.blank]).tail
          = MI.reverse ++ [Symbol.blank] from rfl,
      show ((Symbol.mark :: MI.reverse) ++ [Symbol.blank]).headD Symbol.blank
          = Symbol.mark from rfl,
      show (Symbol.mark :: MI.reverse).reverse ++ Symbol.zero :: bh :: R
          = MI ++ Symbol.mark :: Symbol.zero :: bh :: R from by
        simp [List.reverse_cons, List.append_assoc]] at h
    exact runBounded_mono (by simp only [List.length_cons, List.length_reverse]; omega) h
  have s11 : RunBounded moveRightOnce
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: bh :: R⟩
      ⟨[Symbol.blank], (MI ++ Symbol.mark :: Symbol.zero :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: Symbol.zero :: bh :: R).tail⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: bh :: R⟩
    rwa [moveRight_chain] at h
  have s12 : RunBounded walkRightToNonBit
      ⟨[Symbol.blank], (MI ++ Symbol.mark :: Symbol.zero :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: Symbol.zero :: bh :: R).tail⟩
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: bh :: R⟩ (MI.length + 1) :=
    walkRightToNonBit_runBounded MI [Symbol.blank] (Symbol.zero :: bh :: R) Symbol.mark hMIbits
      (by decide) (by decide) (Nat.le_refl _)
  have s13 : RunBounded moveRightOnce
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: bh :: R⟩
      ⟨Symbol.mark :: (MI.reverse ++ [Symbol.blank]), Symbol.zero, bh :: R⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: bh :: R⟩
    rwa [show (⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: bh :: R⟩ : Tape).moveRight
        = ⟨Symbol.mark :: (MI.reverse ++ [Symbol.blank]), Symbol.zero, bh :: R⟩ from by
      simp [Tape.moveRight]] at h
  have s14 : RunBounded (bubbleDownInsert Symbol.one)
      ⟨Symbol.mark :: (MI.reverse ++ [Symbol.blank]), Symbol.zero, bh :: R⟩
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩
      (MI.length + 4) := by
    have hwb : ∀ s ∈ Symbol.zero :: Symbol.mark :: MI.reverse, s ≠ Symbol.blank := by
      intro s hs; rcases List.mem_cons.1 hs with h | h
      · rw [h]; decide
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; decide
        · exact hRIb s h
    have h := bubbleDownInsert_runBounded Symbol.one (Symbol.zero :: Symbol.mark :: MI.reverse)
      (bh :: R) (by decide) hwb
    rw [show ((Symbol.zero :: Symbol.mark :: MI.reverse) ++ [Symbol.blank]).tail
          = Symbol.mark :: (MI.reverse ++ [Symbol.blank]) from rfl,
      show ((Symbol.zero :: Symbol.mark :: MI.reverse) ++ [Symbol.blank]).headD Symbol.blank
          = Symbol.zero from rfl,
      show (Symbol.zero :: Symbol.mark :: MI.reverse).reverse ++ Symbol.one :: bh :: R
          = MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R from by
        simp [List.reverse_cons, List.append_assoc]] at h
    exact runBounded_mono (by simp only [List.length_cons, List.length_reverse]; omega) h
  have s15 : RunBounded moveRightOnce
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩
      ⟨[Symbol.blank],
        (MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R).tail⟩ 1 := by
    have h := PNP.Complexity.moveRightOnce_runBounded
      ⟨[], Symbol.blank, MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩
    rwa [moveRight_chain] at h
  have s16 : RunBounded walkRightToNonBit
      ⟨[Symbol.blank],
        (MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R).headD Symbol.blank,
        (MI ++ Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R).tail⟩
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: Symbol.one :: bh :: R⟩
      (MI.length + 1) :=
    walkRightToNonBit_runBounded MI [Symbol.blank] (Symbol.zero :: Symbol.one :: bh :: R)
      Symbol.mark hMIbits (by decide) (by decide) (Nat.le_refl _)
  have s17 : RunBounded moveLeftOnce
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: Symbol.one :: bh :: R⟩
      ⟨(MI.reverse ++ [Symbol.blank]).tail, (MI.reverse ++ [Symbol.blank]).headD Symbol.blank,
        Symbol.mark :: Symbol.zero :: Symbol.one :: bh :: R⟩ 1 := by
    have h := PNP.Complexity.moveLeftOnce_runBounded
      ⟨MI.reverse ++ [Symbol.blank], Symbol.mark, Symbol.zero :: Symbol.one :: bh :: R⟩
    rwa [moveLeft_chain] at h
  have hcomp := seq_runBounded_compose _ _ _ _ _ _ _ s1
    (seq_runBounded_compose _ _ _ _ _ _ _ s2
      (seq_runBounded_compose _ _ _ _ _ _ _ s3
        (seq_runBounded_compose _ _ _ _ _ _ _ s4
          (seq_runBounded_compose _ _ _ _ _ _ _ s5
            (seq_runBounded_compose _ _ _ _ _ _ _ s6
              (seq_runBounded_compose _ _ _ _ _ _ _ s7
                (seq_runBounded_compose _ _ _ _ _ _ _ s8
                  (seq_runBounded_compose _ _ _ _ _ _ _ s9
                    (seq_runBounded_compose _ _ _ _ _ _ _ s10
                      (seq_runBounded_compose _ _ _ _ _ _ _ s11
                        (seq_runBounded_compose _ _ _ _ _ _ _ s12
                          (seq_runBounded_compose _ _ _ _ _ _ _ s13
                            (seq_runBounded_compose _ _ _ _ _ _ _ s14
                              (seq_runBounded_compose _ _ _ _ _ _ _ s15
                                (seq_runBounded_compose _ _ _ _ _ _ _ s16 s17)))))))))))))))
  refine runBounded_mono ?_ hcomp
  omega

/-- **`reExpand` step bound** (`2n² + 25n + 30`, `n = |input|`): setup `8n+24` +
    loop `n(2n+15)+1` + teardown `2n+5`; uniform in the budget head/block. -/
theorem reExpand_runBounded (input : BitString) (bh : Symbol) (R : List Symbol)
    (hbh1 : bh ≠ Symbol.zero) (hbh2 : bh ≠ Symbol.one) :
    RunBounded reExpand ⟨(input.map bitToSymbol).reverse ++ [Symbol.mark], bh, R⟩
      ⟨Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
          ++ [Symbol.mark, Symbol.blank]), bh, R⟩
      (2 * (input.length * input.length) + 25 * input.length + 30) := by
  obtain ⟨MI, hMI⟩ : ∃ MI, MI = input.map bitToSymbol := ⟨_, rfl⟩
  rw [← hMI]
  have hMIlen : MI.length = input.length := by rw [hMI, List.length_map]
  have hMIbits : ∀ s ∈ MI, s = Symbol.zero ∨ s = Symbol.one := by
    intro s hs; rw [hMI] at hs; exact map_bitToSymbol_bit input s hs
  have hRIbits : ∀ s ∈ MI.reverse, s = Symbol.zero ∨ s = Symbol.one :=
    fun s hs => hMIbits s (List.mem_reverse.1 hs)
  have hRIlen : MI.reverse.length = MI.length := List.length_reverse
  have hsetup := reExpSetup_runBounded input bh R hbh1 hbh2
  rw [← hMI] at hsetup
  have hloop := reExpLoop_runBounded (Symbol.zero :: Symbol.one :: bh :: R) MI.reverse hRIbits
    (2 * MI.reverse.length + 15) (Nat.le_refl _)
  have hDSbits : ∀ s ∈ (dblSyms MI.reverse).reverse ++ [Symbol.zero, Symbol.one],
      s = Symbol.zero ∨ s = Symbol.one := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · rw [List.mem_reverse, dblSyms, List.mem_flatMap] at h
      obtain ⟨x, hx, hsx⟩ := h
      have hxb := hRIbits x hx
      rcases List.mem_cons.1 hsx with h' | h'
      · rw [h']; exact hxb
      · rcases List.mem_cons.1 h' with h' | h'
        · rw [h']; exact hxb
        · simp at h'
    · rcases List.mem_cons.1 h with h' | h'
      · left; exact h'
      · rcases List.mem_cons.1 h' with h' | h'
        · right; exact h'
        · simp at h'
  have hteardown := reExpTeardown_runBounded
    ((dblSyms MI.reverse).reverse ++ [Symbol.zero, Symbol.one]) R bh hDSbits hbh1 hbh2
  rw [show ((dblSyms MI.reverse).reverse ++ [Symbol.zero, Symbol.one]) ++ bh :: R
      = (dblSyms MI.reverse).reverse ++ Symbol.zero :: Symbol.one :: bh :: R from by
    simp [List.append_assoc]] at hteardown
  have hfin : ((dblSyms MI.reverse).reverse ++ [Symbol.zero, Symbol.one]).reverse
      ++ [Symbol.mark, Symbol.blank]
      = Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
          ++ [Symbol.mark, Symbol.blank]) := by
    rw [List.reverse_append, List.reverse_reverse]
    rw [show dblSyms MI.reverse = ((dbl input).map bitToSymbol).reverse from by
      rw [dblSyms_reverse, hMI, dblSyms_map]]
    simp
  rw [hfin] at hteardown
  have hDSlen : ((dblSyms MI.reverse).reverse ++ [Symbol.zero, Symbol.one]).length
      = 2 * MI.length + 2 := by
    rw [List.length_append, List.length_reverse, dblSyms_length, hRIlen]
    rfl
  have hcomp := seq_runBounded_compose _ _ _ _ _ _ _ hsetup
    (seq_runBounded_compose _ _ _ _ _ _ _ hloop hteardown)
  refine runBounded_mono ?_ hcomp
  have hsq : input.length * (2 * input.length + 15)
      = 2 * (input.length * input.length) + 15 * input.length := by
    rw [Nat.mul_add, Nat.mul_comm input.length 15]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm input.length 2, Nat.mul_assoc]
  rw [hDSlen, hRIlen, hMIlen, hsq]
  omega

/-- **`reExpand` Route C tape obligation, bounded form.** -/
theorem reExpand_runBounded_budget (input : BitString) (B : Nat) :
    ∃ tf, RunBounded reExpand (budgetTapeFor B input) tf
        (2 * (input.length * input.length) + 25 * input.length + 30)
      ∧ Tape.TapeEquiv tf (budgetTapeFor B (dbl input ++ [false, true])) := by
  have hTE : Tape.ListEquiv
      (Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
        ++ [Symbol.mark, Symbol.blank]))
      (((dbl input ++ [false, true]).map bitToSymbol).reverse ++ [Symbol.mark]) := by
    have hleft : ((dbl input ++ [false, true]).map bitToSymbol).reverse
        = Symbol.one :: Symbol.zero :: ((dbl input).map bitToSymbol).reverse := by
      rw [List.map_append, List.reverse_append]
      rfl
    rw [hleft]
    rw [show Symbol.one :: Symbol.zero :: (((dbl input).map bitToSymbol).reverse
          ++ [Symbol.mark, Symbol.blank])
        = ((Symbol.one :: Symbol.zero :: ((dbl input).map bitToSymbol).reverse)
          ++ [Symbol.mark]) ++ [Symbol.blank] from by simp]
    exact listEquiv_append_blank _
  cases B with
  | zero =>
      exact ⟨_, reExpand_runBounded input Symbol.blank [] (by decide) (by decide),
        ⟨rfl, hTE, Tape.ListEquiv.refl _⟩⟩
  | succ m =>
      exact ⟨_, reExpand_runBounded input Symbol.mark (List.replicate m Symbol.mark)
        (by decide) (by decide), ⟨rfl, hTE, Tape.ListEquiv.refl _⟩⟩

-- ============================================================================
-- §8g — content-decoupled step counting: mirrors of
-- `boundedGuessCheck_reachBounded`/`_zero` and `clauseB_of_measureBound` with
-- the budget content `w` decoupled from the NTM input (cf. §7d, which did the
-- same for the acceptance lemmas). All downstream helpers are content-generic;
-- the only `input`-bound parts are `Mb`'s run and the NTM's init config.
-- ============================================================================

/-- **Bounded forward path, content-generalised.** Mirror of
    `boundedGuessCheck_reachBounded` with budget content `w`. -/
theorem boundedGuessCheck_reachBounded_gen {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input w : BitString) (m : Nat) (tf : Tape) (bM : Nat)
    (hMbB : RunBounded Mb (initTape input) tf bM)
    (hTEb : Tape.TapeEquiv tf
      { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
        right := List.replicate m Symbol.mark })
    (cert : BitString) (hfit : cert.length ≤ m + 1)
    (q : Polynomial) (htime : timeComplexity tm (Polynomial.eval q))
    (hacc : accepts tm (w ++ cert)) :
    ∃ k cf, k ≤ bM + ((cert.length + 1)
          + ((((w ++ cert).map bitToSymbol).length + 2 * (m - cert.length) + 7)
            + Polynomial.eval q (w ++ cert).length))
        ∧ NTM.reachIn (boundedGuessCheck Mb tm) (NTM.initConfig (boundedGuessCheck Mb tm) input) cf k
        ∧ cf.state = MachineState.halted HaltState.accept := by
  have hpg : (writeBitsRight cert
        { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
          right := List.replicate m Symbol.mark }).write Symbol.blank
      = { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
          head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } := by
    rw [writeBitsRight_mark_block cert ((w.map bitToSymbol).reverse ++ [Symbol.mark]) m hfit]
    congr 1
    rw [List.map_append, List.reverse_append, List.append_assoc]
  have hmarkfree : ∀ s ∈ (w ++ cert).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs
    rw [List.mem_map] at hs
    obtain ⟨b, _, rfl⟩ := hs
    cases b <;> decide
  obtain ⟨tout, hRunCleanB, hTE⟩ :=
    cleanupReposition_runBounded ((w ++ cert).map bitToSymbol) (m - cert.length)
      hmarkfree (Nat.le_refl _)
  have hTapeEq : Tape.TapeEquiv tout (initTape (w ++ cert)) := by
    rw [← symInitTape_map (w ++ cert)]; exact hTE
  have hVerifyB : ∃ k cf, k ≤ Polynomial.eval q (w ++ cert).length ∧
      NTM.reachIn (TM.toNTM tm)
        { state := MachineState.running tm.start, tape := tout } cf k ∧
      cf.state = MachineState.halted HaltState.accept :=
    nReachAccept_TapeEquiv_bounded (TM.toNTM tm) (MachineState.running tm.start) hTapeEq.symm
      (polyTime_accepts_reachBounded tm q htime (w ++ cert) hacc)
  have hCleanB : ∃ k, k ≤ ((w ++ cert).map bitToSymbol).length + 2 * (m - cert.length) + 7 ∧
      NTM.reachIn (TM.toNTM cleanupReposition)
        { state := MachineState.running cleanupReposition.start,
          tape := { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                    head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
        { state := MachineState.halted HaltState.accept, tape := tout } k :=
    runBounded_toNTM_reachAccept cleanupReposition hRunCleanB
  have hGuessB : ∃ k, k ≤ cert.length + 1 ∧ NTM.reachIn ntmGuessBounded
      { state := MachineState.running 0,
        tape := { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                  right := List.replicate m Symbol.mark } }
      { state := MachineState.halted HaltState.accept,
        tape := { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                  head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
      k := by
    have h := nReachAccept_ntmGuessBounded cert
      ((w.map bitToSymbol).reverse ++ [Symbol.mark]) [] m hfit
    rw [List.append_nil] at h
    rw [hpg] at h
    exact ⟨cert.length + 1, Nat.le_refl _, h⟩
  have hMeasureB : ∃ k, k ≤ bM ∧ NTM.reachIn (TM.toNTM Mb) (NTM.initConfig (TM.toNTM Mb) input)
      { state := MachineState.halted HaltState.accept, tape := tf } k :=
    runBounded_toNTM_initConfig_reachAccept Mb input hMbB
  have hRest2B := nseq_reachAccept_of_bounded (TM.toNTM cleanupReposition) (TM.toNTM tm)
    { state := MachineState.running cleanupReposition.start,
      tape := { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
                head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark } }
    tout _ _ ⟨_, rfl⟩ hCleanB hVerifyB
  have hRest1B := nseq_reachAccept_of_bounded ntmGuessBounded
    (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
    { state := MachineState.running 0,
      tape := { left := (w.map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
                right := List.replicate m Symbol.mark } }
    { left := ((w ++ cert).map bitToSymbol).reverse ++ [Symbol.mark],
      head := Symbol.blank, right := List.replicate (m - cert.length) Symbol.mark }
    _ _ ⟨_, rfl⟩ hGuessB hRest2B
  replace hRest1B := nReachAccept_TapeEquiv_bounded _ _ hTEb.symm hRest1B
  have hTop := nseq_reachAccept_of_bounded (TM.toNTM Mb)
    (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
    (NTM.initConfig (TM.toNTM Mb) input) tf _ _ ⟨_, rfl⟩ hMeasureB hRest1B
  exact hTop

/-- **Bounded forward path, `B = 0` corner, content-generalised.** Mirror of
    `boundedGuessCheck_reachBounded_zero` with budget content `w`. -/
theorem boundedGuessCheck_reachBounded_zero_gen {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (input w : BitString) (tf : Tape) (bM : Nat)
    (hMbB : RunBounded Mb (initTape input) tf bM)
    (hTEb : Tape.TapeEquiv tf (budgetTapeFor 0 w))
    (q : Polynomial) (htime : timeComplexity tm (Polynomial.eval q))
    (hacc : accepts tm (w ++ [])) :
    ∃ k cf, k ≤ bM + (1 + ((((w ++ ([] : BitString)).map bitToSymbol).length + 2 * 0 + 7)
              + Polynomial.eval q (w ++ ([] : BitString)).length))
        ∧ NTM.reachIn (boundedGuessCheck Mb tm) (NTM.initConfig (boundedGuessCheck Mb tm) input) cf k
        ∧ cf.state = MachineState.halted HaltState.accept := by
  have hmarkfree : ∀ s ∈ (w ++ ([] : BitString)).map bitToSymbol, s ≠ Symbol.mark := by
    intro s hs; rw [List.mem_map] at hs; obtain ⟨b, _, rfl⟩ := hs; cases b <;> decide
  obtain ⟨tout, hRunCleanB, hTE⟩ :=
    cleanupReposition_runBounded ((w ++ []).map bitToSymbol) 0 hmarkfree (Nat.le_refl _)
  have hTapeEq : Tape.TapeEquiv tout (initTape (w ++ [])) := by
    rw [← symInitTape_map (w ++ [])]; exact hTE
  have hpgt : (budgetTapeFor 0 w)
      = { left := ((w ++ []).map bitToSymbol).reverse ++ [Symbol.mark],
          head := Symbol.blank, right := List.replicate 0 Symbol.mark } := by
    simp [budgetTapeFor]
  have hGuessB : ∃ k, k ≤ 1 ∧ NTM.reachIn ntmGuessBounded
      { state := MachineState.running 0, tape := budgetTapeFor 0 w }
      { state := MachineState.halted HaltState.accept, tape := budgetTapeFor 0 w } k := by
    refine ⟨1, Nat.le_refl _, ?_⟩
    have := (reachIn_one ntmGuessBounded _ _).mpr
      (stepRel_ntmGuessBounded_halt (budgetTapeFor 0 w))
    simpa [budgetTapeFor, Tape.write] using this
  have hCleanB : ∃ k, k ≤ ((w ++ []).map bitToSymbol).length + 2 * 0 + 7 ∧
      NTM.reachIn (TM.toNTM cleanupReposition)
        { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 w }
        { state := MachineState.halted HaltState.accept, tape := tout } k := by
    obtain ⟨k, hkle, hr⟩ := runBounded_toNTM_reachAccept cleanupReposition hRunCleanB
    refine ⟨k, hkle, ?_⟩
    rw [hpgt]; exact hr
  have hVerifyB : ∃ k cf, k ≤ Polynomial.eval q (w ++ ([] : BitString)).length ∧
      NTM.reachIn (TM.toNTM tm) { state := MachineState.running tm.start, tape := tout } cf k ∧
      cf.state = MachineState.halted HaltState.accept :=
    nReachAccept_TapeEquiv_bounded (TM.toNTM tm) (MachineState.running tm.start) hTapeEq.symm
      (polyTime_accepts_reachBounded tm q htime (w ++ []) hacc)
  have hMeasureB : ∃ k, k ≤ bM ∧ NTM.reachIn (TM.toNTM Mb) (NTM.initConfig (TM.toNTM Mb) input)
      { state := MachineState.halted HaltState.accept, tape := tf } k :=
    runBounded_toNTM_initConfig_reachAccept Mb input hMbB
  have hRest2B := nseq_reachAccept_of_bounded (TM.toNTM cleanupReposition) (TM.toNTM tm)
    { state := MachineState.running cleanupReposition.start, tape := budgetTapeFor 0 w }
    tout _ _ ⟨_, rfl⟩ hCleanB hVerifyB
  have hRest1B := nseq_reachAccept_of_bounded ntmGuessBounded
    (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm))
    { state := MachineState.running 0, tape := budgetTapeFor 0 w }
    (budgetTapeFor 0 w) _ _ ⟨_, rfl⟩ hGuessB hRest2B
  replace hRest1B := nReachAccept_TapeEquiv_bounded _ _ hTEb.symm hRest1B
  have hTop := nseq_reachAccept_of_bounded (TM.toNTM Mb)
    (nseq ntmGuessBounded (nseq (TM.toNTM cleanupReposition) (TM.toNTM tm)))
    (NTM.initConfig (TM.toNTM Mb) input) tf _ _ ⟨_, rfl⟩ hMeasureB hRest1B
  exact hTop

/-- **Conditional clause (b), content-generalised** — `nPolyTime` of
    `boundedGuessCheck Mb tm` when `Mb` lays the budget for bound `eval p n` over
    content `W input` (with `|W input| ≤ eval pW n`) within `eval pM n` steps.
    Mirror of `clauseB_of_measureBound`; the witness polynomial covers
    `eval pM n + eval pW n + 4·eval p n + 8 + eval q (eval pW n + eval p n)`. -/
theorem clauseB_of_measureBound_gen {Nb N : Nat} (Mb : TM Nb) (tm : TM N)
    (W : BitString → BitString) (p pM pW q : Polynomial)
    (htime : timeComplexity tm (Polynomial.eval q))
    (hWlen : ∀ input : BitString, (W input).length ≤ Polynomial.eval pW input.length)
    (hMb : ∀ input : BitString, ∃ tf, RunBounded Mb (initTape input) tf
              (Polynomial.eval pM input.length)
            ∧ Tape.TapeEquiv tf (budgetTapeFor (Polynomial.eval p input.length) (W input))) :
    nPolyTime (boundedGuessCheck Mb tm) := by
  refine ⟨Polynomial.add pM (Polynomial.add pW
      (Polynomial.add (Polynomial.add p (Polynomial.add p (Polynomial.add p p)))
        (Polynomial.add [8] (Polynomial.compose q (Polynomial.add pW p))))), ?_⟩
  intro input hAcc
  obtain ⟨tf, hRunB, hTEbudget⟩ := hMb input
  have hRunTo : RunTo Mb (initTape input) tf := runBounded_to_run hRunB
  obtain ⟨cert, hcertlen, hcertacc⟩ :=
    (boundedGuessCheck_iff_exact_gen Mb tm input (W input)
      (Polynomial.eval p input.length) tf hRunTo hTEbudget).mp hAcc
  have e8 : Polynomial.eval [8] input.length = 8 := by
    show 8 + input.length * 0 = 8
    simp
  have hpTot : Polynomial.eval (Polynomial.add pM (Polynomial.add pW
        (Polynomial.add (Polynomial.add p (Polynomial.add p (Polynomial.add p p)))
          (Polynomial.add [8] (Polynomial.compose q (Polynomial.add pW p)))))) input.length
      = Polynomial.eval pM input.length + Polynomial.eval pW input.length
        + 4 * Polynomial.eval p input.length + 8
        + Polynomial.eval q (Polynomial.eval pW input.length
            + Polynomial.eval p input.length) := by
    simp only [Polynomial.eval_add, Polynomial.eval_compose, e8]
    omega
  have hW := hWlen input
  rcases Nat.eq_zero_or_pos (Polynomial.eval p input.length) with hB0 | hBpos
  · rw [hB0] at hTEbudget hcertlen
    obtain rfl : cert = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hcertlen)
    obtain ⟨k, cf, hk, hreach, hcfacc⟩ :=
      boundedGuessCheck_reachBounded_zero_gen Mb tm input (W input) tf _ hRunB hTEbudget
        q htime hcertacc
    refine ⟨k, cf, hreach, hcfacc, Nat.le_trans hk ?_⟩
    rw [hpTot]
    have hlen : ((W input ++ ([] : BitString)).map bitToSymbol).length = (W input).length := by
      simp
    have hqlen : ((W input ++ ([] : BitString)) : BitString).length = (W input).length := by
      simp
    have hmono : Polynomial.eval q (W input).length
        ≤ Polynomial.eval q (Polynomial.eval pW input.length
            + Polynomial.eval p input.length) :=
      eval_mono_arg q (by omega)
    rw [hlen, hqlen]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, Polynomial.eval p input.length = m + 1 :=
      ⟨Polynomial.eval p input.length - 1, by omega⟩
    have hTEb' : Tape.TapeEquiv tf
        { left := ((W input).map bitToSymbol).reverse ++ [Symbol.mark], head := Symbol.mark,
          right := List.replicate m Symbol.mark } := by
      rw [hm] at hTEbudget; simpa [budgetTapeFor] using hTEbudget
    have hcertlen' : cert.length ≤ m + 1 := by rw [← hm]; exact hcertlen
    obtain ⟨k, cf, hk, hreach, hcfacc⟩ :=
      boundedGuessCheck_reachBounded_gen Mb tm input (W input) m tf _ hRunB hTEb' cert
        hcertlen' q htime hcertacc
    refine ⟨k, cf, hreach, hcfacc, Nat.le_trans hk ?_⟩
    rw [hpTot]
    have hlen : ((W input ++ cert).map bitToSymbol).length = (W input).length + cert.length := by
      rw [List.length_map, List.length_append]
    have hqlen : (W input ++ cert).length = (W input).length + cert.length :=
      List.length_append
    have hmono : Polynomial.eval q ((W input).length + cert.length)
        ≤ Polynomial.eval q (Polynomial.eval pW input.length
            + Polynomial.eval p input.length) :=
      eval_mono_arg q (by omega)
    rw [hlen, hqlen]
    omega

-- ============================================================================
-- §8h — DISCHARGE: `DblBudgetMeasure` holds for every poly-time verifier, so
-- the backward direction `inNP_verifier_sd → inNP` and the full equivalence
-- `np_equiv_sd` are unconditional theorems. `Mb := seq Mb₀ reExpand` where
-- `Mb₀` is the proven clean measure machine (`measureMachine_polyBounded`):
-- measure `eval p |input|` on the clean `initTape input`, then `reExpand`
-- re-doubles the budget CONTENT to `dbl input ++ [false,true]`, so
-- `boundedGuessCheck Mb tm` guesses `cert ≤ eval p |input|` and runs `tm` on
-- `(dbl input ++ [false,true]) ++ cert = encodeSD input cert`.
-- ============================================================================

/-- `eval [30,25,2] n = 2n² + 25n + 30` (the `reExpand` step bound as a polynomial). -/
theorem eval_reExpandPoly (n : Nat) :
    Polynomial.eval [30, 25, 2] n = 2 * (n * n) + 25 * n + 30 := by
  show 30 + n * (25 + n * (2 + n * 0)) = _
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_comm n 25,
    ← Nat.mul_assoc, Nat.mul_comm (n * n) 2]
  omega

/-- **Route C's sole obligation, DISCHARGED.** For every poly-time sd-verifier
    `tm` and cert polynomial `p`, `Mb := seq Mb₀ reExpand` measures the fine
    budget `eval p |input|` over content `dbl input ++ [false,true]` from the
    clean `initTape input`, and `boundedGuessCheck Mb tm` is poly-time. -/
theorem dblBudgetMeasure_all {N : Nat} (tm : TM N) (p : Polynomial)
    (hpoly : polyTime tm) : DblBudgetMeasure tm p := by
  obtain ⟨Nb, Mb0, pM, hMb0⟩ := measureMachine_polyBounded p
  obtain ⟨q, htime⟩ := hpoly
  -- the combined measure machine, bounded + budget-laying over the doubled content
  have hMb : ∀ input : BitString, ∃ tf,
      RunBounded (seq Mb0 reExpand) (initTape input) tf
        (Polynomial.eval (Polynomial.add pM [30, 25, 2]) input.length)
      ∧ Tape.TapeEquiv tf
          (budgetTapeFor (Polynomial.eval p input.length) (dbl input ++ [false, true])) := by
    intro input
    obtain ⟨t1, hRun1, hTE1⟩ := hMb0 input
    obtain ⟨t2, hRun2, hTE2⟩ :=
      reExpand_runBounded_budget input (Polynomial.eval p input.length)
    obtain ⟨t2', hRun2', hTE2'⟩ := runBounded_tapeEquiv reExpand hRun2 hTE1.symm
    refine ⟨t2', ?_, Tape.TapeEquiv.trans (Tape.TapeEquiv.symm hTE2') hTE2⟩
    have hcomp := seq_runBounded_compose _ _ _ _ _ _ _ hRun1 hRun2'
    refine runBounded_mono ?_ hcomp
    rw [Polynomial.eval_add, eval_reExpandPoly]
    omega
  refine ⟨_, seq Mb0 reExpand, ?_, ?_⟩
  · intro input
    obtain ⟨tf, hRunB, hTE⟩ := hMb input
    exact ⟨tf, runBounded_to_run hRunB, hTE⟩
  · refine clauseB_of_measureBound_gen (seq Mb0 reExpand) tm
      (fun input => dbl input ++ [false, true]) p (Polynomial.add pM [30, 25, 2]) [2, 2] q
      htime ?_ hMb
    intro input
    rw [List.length_append, dbl_length]
    show 2 * input.length + 2 ≤ 2 + input.length * (2 + input.length * 0)
    rw [Nat.mul_zero, Nat.add_zero]
    omega

/-- **The backward direction, UNCONDITIONAL: `inNP_verifier_sd L → inNP L`.**
    Route C assembled: `boundedGuessCheck (seq Mb₀ reExpand) tm` recognises `L`
    (content-generalised exact-budget iff) in polynomial time. -/
theorem inNP_verifier_sd_to_inNP {L : Problems.Language}
    (h : inNP_verifier_sd L) : inNP L :=
  inNP_verifier_sd_to_inNP_routeC h (fun _ tm p hp => dblBudgetMeasure_all tm p hp)

/-- **The NP/verifier equivalence for the self-delimiting encoding — a THEOREM,
    no hypotheses, no axioms beyond `propext`/`Classical.choice`/`Quot.sound`.**
    Forward: `inNP_to_verifier_sd` (the choice-sequence simulator). Backward:
    Route C (`reExpand` + content-generalised bounded guess-and-check). -/
theorem inNP_iff_inNP_verifier_sd {L : Problems.Language} :
    inNP L ↔ inNP_verifier_sd L :=
  np_equiv_sd_routeC (fun _ tm p hp => dblBudgetMeasure_all tm p hp)

end PNP.Complexity
