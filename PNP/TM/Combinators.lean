import PNP.TM.Execution

/-!
# Turing-Machine Combinators (WTF Wave 2, Stage 2a-pre)

A small library of gadgets for composing TMs in a structured, reusable
way. Built on top of `PNP.TM.Machine` / `PNP.TM.Execution` with no model
changes — the combinators are pure constructions.

## Why a combinator layer

The UTM (Stage 2a), s-m-n machine (Stage 2b), and Kleene-diagonal machine
(Stage 2c) all share a common shape: parse-or-prepare a tape segment, then
run a universal simulation phase, then halt. Encoding that shape as named
combinators lets each downstream construction read as a composition rather
than a monolithic transition table.

## Combinator: `seq M₁ M₂`

Sequential composition. Run `M₁`; if it would `halted accept`, transition
into `M₂`'s start state (with the tape `M₁` left behind). `halted reject`
from either side is preserved as the overall outcome.

### State arithmetic conventions

For `seq M₁ M₂ : TM (n + m)`:
- States `0..n-1` correspond to `M₁`'s states `Fin n` (`liftFinLeft`).
- States `n..n+m-1` correspond to `M₂`'s states `Fin m` with offset `n`
  (`liftFinRight`).

`halted accept` from `M₁` is redirected to `running (M₂.start lifted)`.
`halted reject` from either side is preserved.

### Key lemmas

- `step_seq_left` / `step_seq_right` — single-step decomposition.
- `step_seq_redirect` — single-step decomposition at the M₁→M₂ jump.
- `step_seq_right_unified` — single-step right-phase (no hypothesis).
- `steps_seq_left_match` — multi-step left correspondence (while M₁
  stays running).
- `steps_seq_right_match` — multi-step right correspondence (no
  hypothesis).
- `seq_accepts_of_chain` — forward direction of `accepts (seq M₁ M₂)`
  via a chained M₁-then-M₂ witness.
- `seq_acceptsIn_of_chain` — step-counted version of the above
  (`acceptsIn (j + 1 + k)`).

## Deferred gadgets

`tapePrepender`, `branchOnSymbol`, and other tape-manipulation gadgets
are not yet implemented — they are deferred to Stage 2a (UTM
construction), where their exact specification will be driven by the
UTM's transition-table structure. For Stage 2a-pre, `seq` is the only
load-bearing gadget; the rest can be added in context.
-/

namespace PNP.TM

open PNP.Strings

-- ============================================================================
-- Section 1: State-lifting helpers
-- ============================================================================

/-- Lift a `Fin n` to `Fin (n + m)` (no offset). -/
def liftFinLeft {n : Nat} (m : Nat) (i : Fin n) : Fin (n + m) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

/-- Lift a `Fin m` to `Fin (n + m)` with offset `n`. -/
def liftFinRight (n : Nat) {m : Nat} (i : Fin m) : Fin (n + m) :=
  ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩

/-- Lift a machine state from `MachineState n` to `MachineState (n + m)`
    (no offset). Halt states pass through unchanged. -/
def liftStateLeft {n : Nat} (m : Nat) : MachineState n → MachineState (n + m)
  | MachineState.running q  => MachineState.running (liftFinLeft m q)
  | MachineState.halted  hs => MachineState.halted hs

/-- Lift a machine state from `MachineState m` to `MachineState (n + m)`
    with offset `n`. Halt states pass through unchanged. -/
def liftStateRight (n : Nat) {m : Nat} : MachineState m → MachineState (n + m)
  | MachineState.running q  => MachineState.running (liftFinRight n q)
  | MachineState.halted  hs => MachineState.halted hs

@[simp] theorem liftFinLeft_val {n : Nat} (m : Nat) (i : Fin n) :
    (liftFinLeft m i).val = i.val := rfl

@[simp] theorem liftFinRight_val (n : Nat) {m : Nat} (i : Fin m) :
    (liftFinRight n i).val = n + i.val := rfl

-- ============================================================================
-- Section 2: Sequential composition (`seq`)
-- ============================================================================

/-- Lift an `M₁`-transition to the combined state space `Fin (n + m)`,
    redirecting `halted accept` to `running (M₂.start lifted)`.

    This is what makes `seq` "sequential": when M₁ would halt-accept,
    we instead enter M₂'s start state, preserving the tape modification. -/
def liftTransitionLeftRedirect
    {n : Nat} (m : Nat) (M₂_start : Fin m) (tr : Transition n) : Transition (n + m) :=
  { nextState :=
      match tr.nextState with
      | MachineState.halted HaltState.accept => MachineState.running (liftFinRight n M₂_start)
      | s => liftStateLeft m s
    write := tr.write
    move  := tr.move }

/-- Lift an `M₂`-transition to the combined state space `Fin (n + m)`
    with offset `n`. Halts pass through unchanged. -/
def liftTransitionRight
    (n : Nat) {m : Nat} (tr : Transition m) : Transition (n + m) :=
  { nextState := liftStateRight n tr.nextState
    write     := tr.write
    move      := tr.move }

/-- **Sequential composition** of two TMs.

    `seq M₁ M₂` runs `M₁` first (using states `0..n-1`). When `M₁`'s
    transition would yield `halted accept`, the combined machine
    instead transitions into `running (M₂.start lifted)` — `M₂`'s start
    state, on the tape `M₁` left behind. `M₂` then runs from there
    (using states `n..n+m-1`). `halted reject` from either machine is
    preserved.

    The combined machine has `n + m` running states; `M₁.start` lifted is
    the initial state. -/
def seq {n m : Nat} (M₁ : TM n) (M₂ : TM m) : TM (n + m) where
  start := liftFinLeft m M₁.start
  transition := fun q s =>
    if h : q.val < n then
      liftTransitionLeftRedirect m M₂.start (M₁.transition ⟨q.val, h⟩ s)
    else
      have h2 : q.val - n < m := by
        have hlt := q.isLt
        omega
      liftTransitionRight n (M₂.transition ⟨q.val - n, h2⟩ s)

/-- `seq`'s transition in M₁'s state space reduces to the lifted
    M₁-transition with halt-accept redirection. -/
theorem seq_transition_left {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (q : Fin n) (s : Symbol) :
    (seq M₁ M₂).transition (liftFinLeft m q) s =
      liftTransitionLeftRedirect m M₂.start (M₁.transition q s) := by
  show (if h : (liftFinLeft m q).val < n then
          liftTransitionLeftRedirect m M₂.start
            (M₁.transition ⟨(liftFinLeft m q).val, h⟩ s)
        else _) = _
  have h : (liftFinLeft m q).val < n := q.isLt
  rw [dif_pos h]
  -- Goal: liftTransitionLeftRedirect _ _ (M₁.transition ⟨q.val, h⟩ s) = lift_ _ _ (M₁.transition q s)
  have hq : (⟨(liftFinLeft m q).val, h⟩ : Fin n) = q := Fin.ext rfl
  rw [hq]

/-- `seq`'s transition in M₂'s state space (offset by `n`) reduces to
    the lifted M₂-transition. -/
theorem seq_transition_right {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (q : Fin m) (s : Symbol) :
    (seq M₁ M₂).transition (liftFinRight n q) s =
      liftTransitionRight n (M₂.transition q s) := by
  show (if h : (liftFinRight n q).val < n then _
        else liftTransitionRight n
          (M₂.transition ⟨(liftFinRight n q).val - n, _⟩ s)) = _
  have h : ¬ (liftFinRight n q).val < n := by
    show ¬ n + q.val < n
    omega
  rw [dif_neg h]
  -- Goal: liftTransitionRight n (M₂.transition ⟨n+q.val - n, _⟩ s) = liftTransitionRight n (M₂.transition q s)
  have hq : (⟨(liftFinRight n q).val - n,
              by show n + q.val - n < m; have := q.isLt; omega⟩ : Fin m) = q := by
    apply Fin.ext
    show n + q.val - n = q.val
    omega
  rw [hq]

-- ============================================================================
-- Section 3: Single-step behavior of `seq`
-- ============================================================================

/-- **Left-phase single step.** A `seq` step from a config whose state is
    `running (liftFinLeft m q)` reduces to the `M₁` step (with the
    halt-accept redirect applied). The tape modification is M₁'s. -/
theorem step_seq_left {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (q : Fin n) (t : Tape) :
    step (seq M₁ M₂) { state := MachineState.running (liftFinLeft m q), tape := t } =
      { state := (liftTransitionLeftRedirect m M₂.start (M₁.transition q t.read)).nextState
        tape  := applyMove (t.write (M₁.transition q t.read).write)
                            (M₁.transition q t.read).move } := by
  unfold step
  simp only
  rw [seq_transition_left]
  -- `.write` and `.move` of `liftTransitionLeftRedirect` are just the wrapped fields.
  rfl

/-- **Right-phase single step.** A `seq` step from a config whose state is
    `running (liftFinRight n q)` reduces to the `M₂` step (with the state
    lifted by `liftStateRight`). The tape modification is M₂'s. -/
theorem step_seq_right {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (q : Fin m) (t : Tape) :
    step (seq M₁ M₂) { state := MachineState.running (liftFinRight n q), tape := t } =
      { state := liftStateRight n (M₂.transition q t.read).nextState
        tape  := applyMove (t.write (M₂.transition q t.read).write)
                            (M₂.transition q t.read).move } := by
  unfold step
  simp only
  rw [seq_transition_right]
  rfl

-- ============================================================================
-- Section 4: Multi-step correspondence — M₁ phase
-- ============================================================================

/-- **Multi-step left-phase correspondence.** If `M₁` stays in a running
    state for all of `0..k`, then `seq M₁ M₂`'s execution from a left-lifted
    starting configuration matches `M₁`'s execution (with state lifted by
    `liftStateLeft`, tape identical).

    This is the load-bearing inductive lemma for `seq_accepts`'s forward
    direction up to the halt-accept moment. -/
theorem steps_seq_left_match {n m : Nat} (M₁ : TM n) (M₂ : TM m) (c₁ : Config n)
    (k : Nat) (h : ∀ i ≤ k, ∃ q, (steps M₁ c₁ i).state = MachineState.running q) :
    steps (seq M₁ M₂)
        { state := liftStateLeft m c₁.state, tape := c₁.tape } k =
      { state := liftStateLeft m (steps M₁ c₁ k).state
        tape  := (steps M₁ c₁ k).tape } := by
  induction k with
  | zero => rfl
  | succ j ih =>
      have h_j : ∀ i ≤ j, ∃ q, (steps M₁ c₁ i).state = MachineState.running q :=
        fun i hi => h i (Nat.le_succ_of_le hi)
      have ih' := ih h_j
      obtain ⟨q_j, hq_j⟩ := h j (Nat.le_succ j)
      obtain ⟨q_j1, hq_j1⟩ := h (j + 1) (Nat.le_refl _)
      -- Compute M₁'s (j+1)-step explicitly via the running-q_j hypothesis.
      have h_step_M₁ : step M₁ (steps M₁ c₁ j) =
          { state := (M₁.transition q_j (steps M₁ c₁ j).tape.read).nextState
            tape  := applyMove ((steps M₁ c₁ j).tape.write
                                 (M₁.transition q_j (steps M₁ c₁ j).tape.read).write)
                                (M₁.transition q_j (steps M₁ c₁ j).tape.read).move } := by
        unfold step
        rw [hq_j]
      -- From hq_j1, the post-step state (= step M₁ (steps M₁ c₁ j)).state is `running q_j1`.
      have h_post_state : (step M₁ (steps M₁ c₁ j)).state = MachineState.running q_j1 := hq_j1
      rw [h_step_M₁] at h_post_state
      -- h_post_state : (M₁.transition q_j _).nextState = MachineState.running q_j1
      -- Expand seq's (j+1)-step via ih' and step_seq_left.
      show step (seq M₁ M₂) (steps (seq M₁ M₂) _ j) =
        { state := liftStateLeft m (steps M₁ c₁ (j + 1)).state
          tape  := (steps M₁ c₁ (j + 1)).tape }
      rw [ih', hq_j]
      show step (seq M₁ M₂)
            { state := MachineState.running (liftFinLeft m q_j)
              tape  := (steps M₁ c₁ j).tape } = _
      rw [step_seq_left M₁ M₂ q_j (steps M₁ c₁ j).tape]
      -- RHS: substitute h_step_M₁ for the steps M₁ c₁ (j+1) expression.
      show ({ state := (liftTransitionLeftRedirect m M₂.start
                          (M₁.transition q_j (steps M₁ c₁ j).tape.read)).nextState
              tape  := applyMove ((steps M₁ c₁ j).tape.write
                                    (M₁.transition q_j (steps M₁ c₁ j).tape.read).write)
                                  (M₁.transition q_j (steps M₁ c₁ j).tape.read).move
            } : Config (n + m)) =
            { state := liftStateLeft m (steps M₁ c₁ (j + 1)).state
              tape  := (steps M₁ c₁ (j + 1)).tape }
      have h_step_eq : steps M₁ c₁ (j + 1) = step M₁ (steps M₁ c₁ j) := rfl
      rw [h_step_eq, h_step_M₁]
      -- Now both sides have the same tape. State: the LHS uses the redirect lift, the RHS uses liftStateLeft.
      -- Case-split on the M₁ nextState; only running survives.
      cases hns : (M₁.transition q_j (steps M₁ c₁ j).tape.read).nextState with
      | halted hs =>
          rw [hns] at h_post_state
          cases h_post_state
      | running q_post =>
          simp [liftTransitionLeftRedirect, hns, liftStateLeft]

-- ============================================================================
-- Section 5: Right-phase correspondence — M₂'s steps inside seq
-- ============================================================================

/-- **Right-phase single step (unified).** A single `seq` step from a
    right-lifted config (any state) matches a single `M₂` step.

    Unlike `step_seq_left`, this needs no hypothesis: halted states pass
    through identically on both sides (`halted_stays`). -/
theorem step_seq_right_unified {n m : Nat} (M₁ : TM n) (M₂ : TM m) (c₂ : Config m) :
    step (seq M₁ M₂) { state := liftStateRight n c₂.state, tape := c₂.tape } =
      { state := liftStateRight n (step M₂ c₂).state
        tape  := (step M₂ c₂).tape } := by
  cases h_state : c₂.state with
  | running q =>
      -- liftStateRight n (running q) = running (liftFinRight n q).
      show step (seq M₁ M₂)
              ⟨MachineState.running (liftFinRight n q), c₂.tape⟩ = _
      rw [step_seq_right M₁ M₂ q c₂.tape]
      have h_step_M₂ : step M₂ c₂ =
          { state := (M₂.transition q c₂.tape.read).nextState
            tape  := applyMove (c₂.tape.write (M₂.transition q c₂.tape.read).write)
                                (M₂.transition q c₂.tape.read).move } := by
        unfold step
        rw [h_state]
      rw [h_step_M₂]
  | halted hs =>
      -- liftStateRight n (halted hs) = halted hs; both sides no-op.
      show step (seq M₁ M₂) ⟨MachineState.halted hs, c₂.tape⟩ =
            ⟨liftStateRight n (step M₂ c₂).state, (step M₂ c₂).tape⟩
      have h_M₂_halted : c₂.IsHalted := ⟨hs, h_state⟩
      rw [halted_stays h_M₂_halted, h_state]
      rfl

/-- **Multi-step right-phase correspondence.** `seq M₁ M₂`'s execution from
    a right-lifted starting configuration tracks `M₂`'s execution exactly
    (with state lifted by `liftStateRight`, tape identical). No hypothesis
    is needed — halted states pass through on both sides. -/
theorem steps_seq_right_match {n m : Nat} (M₁ : TM n) (M₂ : TM m) (c₂ : Config m) (k : Nat) :
    steps (seq M₁ M₂) { state := liftStateRight n c₂.state, tape := c₂.tape } k =
      { state := liftStateRight n (steps M₂ c₂ k).state
        tape  := (steps M₂ c₂ k).tape } := by
  induction k with
  | zero => rfl
  | succ j ih =>
      show step (seq M₁ M₂) (steps (seq M₁ M₂) _ j) =
        { state := liftStateRight n (step M₂ (steps M₂ c₂ j)).state
          tape  := (step M₂ (steps M₂ c₂ j)).tape }
      rw [ih]
      -- Apply the unified single-step lemma at the j-th M₂ config.
      exact step_seq_right_unified M₁ M₂ (steps M₂ c₂ j)

-- ============================================================================
-- Section 6: Redirect transition — M₁ halt-accept becomes M₂.start
-- ============================================================================

/-- **Redirect transition.** When `M₁`'s transition at running state `q` /
    symbol `s` would yield `halted accept`, the corresponding `seq` step
    instead yields `running (M₂.start lifted)`, with the same tape
    modification. -/
theorem step_seq_redirect {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (q : Fin n) (t : Tape)
    (h_acc : (M₁.transition q t.read).nextState = MachineState.halted HaltState.accept) :
    step (seq M₁ M₂) { state := MachineState.running (liftFinLeft m q), tape := t } =
      { state := MachineState.running (liftFinRight n M₂.start)
        tape  := applyMove (t.write (M₁.transition q t.read).write)
                            (M₁.transition q t.read).move } := by
  rw [step_seq_left M₁ M₂ q t]
  simp [liftTransitionLeftRedirect, h_acc]

-- ============================================================================
-- Section 7: Forward seq_accepts
-- ============================================================================

/-- **Forward direction of `seq_accepts` (via a chained witness).**

    If `M₁` reaches `halted accept` at step `j + 1` from `initConfig M₁ x`,
    with all earlier steps in running states, AND `M₂` accepts from the
    configuration `⟨running M₂.start, M₁'s tape at step j+1⟩`, then
    `seq M₁ M₂` accepts `x`.

    This is the load-bearing forward direction for using `seq` to chain
    a "preprocessor" `M₁` (e.g., `tapePrepender`) with a "main computation"
    `M₂` (e.g., the UTM). -/
theorem seq_accepts_of_chain {n m : Nat} (M₁ : TM n) (M₂ : TM m) (x : BitString)
    (j : Nat)
    (h_run : ∀ i ≤ j, ∃ q, (steps M₁ (initConfig M₁ x) i).state = MachineState.running q)
    (h_acc_next : (steps M₁ (initConfig M₁ x) (j + 1)).state =
                    MachineState.halted HaltState.accept)
    (h_M₂_acc : acceptsFromConfig M₂
                  { state := MachineState.running M₂.start
                    tape  := (steps M₁ (initConfig M₁ x) (j + 1)).tape }) :
    accepts (seq M₁ M₂) x := by
  -- Step (1): seq tracks M₁ for the first j steps.
  -- initConfig (seq M₁ M₂) x is ⟨running (seq.start), initTape x⟩;
  -- seq.start = liftFinLeft m M₁.start; initTape x is shared.
  have h_init_eq : initConfig (seq M₁ M₂) x =
      { state := liftStateLeft m (initConfig M₁ x).state
        tape  := (initConfig M₁ x).tape } := by
    show ({ state := MachineState.running (seq M₁ M₂).start
            tape  := initTape x } : Config (n + m)) =
          { state := liftStateLeft m (MachineState.running M₁.start)
            tape  := initTape x }
    rfl
  -- At step j (still running M₁), seq's config matches the lift.
  have h_match_j : steps (seq M₁ M₂) (initConfig (seq M₁ M₂) x) j =
      { state := liftStateLeft m (steps M₁ (initConfig M₁ x) j).state
        tape  := (steps M₁ (initConfig M₁ x) j).tape } := by
    rw [h_init_eq]
    exact steps_seq_left_match M₁ M₂ (initConfig M₁ x) j h_run
  -- Get q_j at step j.
  obtain ⟨q_j, hq_j⟩ := h_run j (Nat.le_refl j)
  -- At step j+1, M₁'s transition emits halt-accept. Compute its nextState/tape.
  have h_step_M₁ : step M₁ (steps M₁ (initConfig M₁ x) j) =
      { state := (M₁.transition q_j (steps M₁ (initConfig M₁ x) j).tape.read).nextState
        tape  := applyMove
                    ((steps M₁ (initConfig M₁ x) j).tape.write
                      (M₁.transition q_j (steps M₁ (initConfig M₁ x) j).tape.read).write)
                    (M₁.transition q_j (steps M₁ (initConfig M₁ x) j).tape.read).move } := by
    unfold step
    rw [hq_j]
  have h_acc_at_j_plus_1 :
      (M₁.transition q_j (steps M₁ (initConfig M₁ x) j).tape.read).nextState =
        MachineState.halted HaltState.accept := by
    have : (step M₁ (steps M₁ (initConfig M₁ x) j)).state =
            MachineState.halted HaltState.accept := h_acc_next
    rw [h_step_M₁] at this
    exact this
  -- Apply the redirect to compute seq's (j+1)-step config.
  have h_seq_j1 :
      steps (seq M₁ M₂) (initConfig (seq M₁ M₂) x) (j + 1) =
        { state := MachineState.running (liftFinRight n M₂.start)
          tape  := (steps M₁ (initConfig M₁ x) (j + 1)).tape } := by
    show step (seq M₁ M₂)
            (steps (seq M₁ M₂) (initConfig (seq M₁ M₂) x) j) = _
    rw [h_match_j, hq_j]
    show step (seq M₁ M₂)
          { state := MachineState.running (liftFinLeft m q_j)
            tape  := (steps M₁ (initConfig M₁ x) j).tape } = _
    rw [step_seq_redirect M₁ M₂ q_j (steps M₁ (initConfig M₁ x) j).tape h_acc_at_j_plus_1]
    -- The tape on the LHS is `applyMove ...`; on the RHS, it's M₁'s tape at j+1.
    -- These match because steps M₁ ... (j+1) = step M₁ (steps M₁ ... j), and the
    -- step M₁ at running q_j unfolds to the same applyMove (via h_step_M₁).
    have h_step_eq : steps M₁ (initConfig M₁ x) (j + 1) =
                      step M₁ (steps M₁ (initConfig M₁ x) j) := rfl
    rw [h_step_eq, h_step_M₁]
  -- Step (3): from this config, by steps_seq_right_match, seq tracks M₂.
  -- Get k such that M₂ accepts.
  obtain ⟨k, hk⟩ := h_M₂_acc
  -- Use steps_seq_right_match: from ⟨running M₂.start, tape⟩ = ⟨liftStateRight n (running M₂.start), tape⟩.
  refine ⟨j + 1 + k, ?_⟩
  rw [steps_add]
  rw [h_seq_j1]
  -- Now use steps_seq_right_match on the config ⟨running M₂.start, M₁'s tape at j+1⟩.
  have h_c₂_state : ((⟨MachineState.running M₂.start,
                       (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ : Config m)).state =
                     MachineState.running M₂.start := rfl
  have h_lift_eq :
      ({ state := MachineState.running (liftFinRight n M₂.start)
         tape  := (steps M₁ (initConfig M₁ x) (j + 1)).tape } : Config (n + m)) =
        { state := liftStateRight n
                      (⟨MachineState.running M₂.start,
                        (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ : Config m).state
          tape  := (⟨MachineState.running M₂.start,
                     (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ : Config m).tape } := rfl
  rw [h_lift_eq]
  rw [steps_seq_right_match M₁ M₂
        ⟨MachineState.running M₂.start, (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ k]
  -- Now show the lifted halt-accept state.
  show liftStateRight n
        (steps M₂ ⟨MachineState.running M₂.start,
                   (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ k).state =
      MachineState.halted HaltState.accept
  rw [hk]
  rfl

/-- **Reusable seq tape+step composition.** Generalizes
    `seq_accepts_of_chain` to produce the *exact resulting config* (halt
    state + tape) and step count, so composite gadgets can chain their
    tape post-conditions.

    If from `c`, `M₁` is running for all `i ≤ j` and halt-accepts at step
    `j + 1`, and `M₂` started fresh on `M₁`'s post-tape halt-accepts at
    step `k`, then `seq M₁ M₂` (from the left-lifted `c`) halt-accepts at
    step `j + 1 + k` with `M₂`'s final tape.

    Apply with `c := ⟨running M₁.start, t⟩` to chain a gadget `M₁`'s tape
    post-condition (from tape `t`) with the rest of a `seq` pipeline. -/
theorem steps_seq_chain_tape {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (c : Config n) (j k : Nat)
    (h_run : ∀ i ≤ j, ∃ q, (steps M₁ c i).state = MachineState.running q)
    (h_acc1 : (steps M₁ c (j + 1)).state = MachineState.halted HaltState.accept)
    (h_acc2 : (steps M₂
        ⟨MachineState.running M₂.start, (steps M₁ c (j + 1)).tape⟩ k).state =
        MachineState.halted HaltState.accept) :
    steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ (j + 1 + k) =
      ⟨MachineState.halted HaltState.accept,
       (steps M₂ ⟨MachineState.running M₂.start, (steps M₁ c (j + 1)).tape⟩ k).tape⟩ := by
  have h_match_j : steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ j =
      ⟨liftStateLeft m (steps M₁ c j).state, (steps M₁ c j).tape⟩ :=
    steps_seq_left_match M₁ M₂ c j h_run
  obtain ⟨q_j, hq_j⟩ := h_run j (Nat.le_refl j)
  have h_step_M₁ : step M₁ (steps M₁ c j) =
      { state := (M₁.transition q_j (steps M₁ c j).tape.read).nextState
        tape := applyMove ((steps M₁ c j).tape.write
                  (M₁.transition q_j (steps M₁ c j).tape.read).write)
                  (M₁.transition q_j (steps M₁ c j).tape.read).move } := by
    unfold step; rw [hq_j]
  have h_acc_at : (M₁.transition q_j (steps M₁ c j).tape.read).nextState =
      MachineState.halted HaltState.accept := by
    have h : (step M₁ (steps M₁ c j)).state = MachineState.halted HaltState.accept := h_acc1
    rw [h_step_M₁] at h; exact h
  have h_seq_j1 : steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ (j + 1) =
      ⟨MachineState.running (liftFinRight n M₂.start), (steps M₁ c (j + 1)).tape⟩ := by
    show step (seq M₁ M₂) (steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ j) = _
    rw [h_match_j, hq_j]
    show step (seq M₁ M₂)
          ⟨MachineState.running (liftFinLeft m q_j), (steps M₁ c j).tape⟩ = _
    rw [step_seq_redirect M₁ M₂ q_j (steps M₁ c j).tape h_acc_at]
    have h_step_eq : steps M₁ c (j + 1) = step M₁ (steps M₁ c j) := rfl
    rw [h_step_eq, h_step_M₁]
  rw [steps_add, h_seq_j1]
  have h_lift_eq :
      (⟨MachineState.running (liftFinRight n M₂.start),
         (steps M₁ c (j + 1)).tape⟩ : Config (n + m)) =
      ⟨liftStateRight n
          (⟨MachineState.running M₂.start, (steps M₁ c (j + 1)).tape⟩ : Config m).state,
       (⟨MachineState.running M₂.start, (steps M₁ c (j + 1)).tape⟩ : Config m).tape⟩ := rfl
  rw [h_lift_eq,
      steps_seq_right_match M₁ M₂
        ⟨MachineState.running M₂.start, (steps M₁ c (j + 1)).tape⟩ k]
  congr 1
  rw [h_acc2]
  rfl

/-- **Composition-friendly form of `steps_seq_chain_tape`.** Starts from
    `⟨running (seq M₁ M₂).start, t⟩` and takes the intermediate / final
    tapes (`tmid`, `tfin`) explicitly, so nested `seq`s compose without
    `liftStateLeft` bookkeeping. If `M₁` (from `t`) runs for `i ≤ j` and
    halt-accepts at `j+1` leaving `tmid`, and `M₂` (fresh on `tmid`)
    halt-accepts at `k` leaving `tfin`, then `seq M₁ M₂` halt-accepts at
    `j+1+k` leaving `tfin`. -/
theorem steps_seq_chain_tape' {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (t tmid tfin : Tape) (j k : Nat)
    (h_run : ∀ i ≤ j, ∃ q,
      (steps M₁ ⟨MachineState.running M₁.start, t⟩ i).state = MachineState.running q)
    (h_acc1 : (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j + 1)).state =
                MachineState.halted HaltState.accept)
    (h_tape1 : (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j + 1)).tape = tmid)
    (h_acc2 : (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ k).state =
                MachineState.halted HaltState.accept)
    (h_tape2 : (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ k).tape = tfin) :
    steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ (j + 1 + k) =
      ⟨MachineState.halted HaltState.accept, tfin⟩ := by
  have h := steps_seq_chain_tape M₁ M₂ ⟨MachineState.running M₁.start, t⟩ j k h_run h_acc1
    (by rw [h_tape1]; exact h_acc2)
  rw [h_tape1, h_tape2] at h
  exact h

/-- **The redirect configuration of a `seq`.** After `M₁` (running for
    `i ≤ j`) halt-accepts at step `j + 1` leaving tape `tmid`, the
    composite `seq M₁ M₂` is at `⟨running (liftFinRight n M₂.start), tmid⟩`
    — it has redirected into `M₂`'s start. (Factored out of
    `steps_seq_chain_tape`; reused by `steps_seq_chain_running`.) -/
theorem steps_seq_redirect_config {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (c : Config n) (tmid : Tape) (j : Nat)
    (h_run : ∀ i ≤ j, ∃ q, (steps M₁ c i).state = MachineState.running q)
    (h_acc1 : (steps M₁ c (j + 1)).state = MachineState.halted HaltState.accept)
    (h_tape1 : (steps M₁ c (j + 1)).tape = tmid) :
    steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ (j + 1)
      = ⟨MachineState.running (liftFinRight n M₂.start), tmid⟩ := by
  have h_match_j : steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ j =
      ⟨liftStateLeft m (steps M₁ c j).state, (steps M₁ c j).tape⟩ :=
    steps_seq_left_match M₁ M₂ c j h_run
  obtain ⟨q_j, hq_j⟩ := h_run j (Nat.le_refl j)
  have h_step_M₁ : step M₁ (steps M₁ c j) =
      { state := (M₁.transition q_j (steps M₁ c j).tape.read).nextState
        tape := applyMove ((steps M₁ c j).tape.write
                  (M₁.transition q_j (steps M₁ c j).tape.read).write)
                  (M₁.transition q_j (steps M₁ c j).tape.read).move } := by
    unfold step; rw [hq_j]
  have h_acc_at : (M₁.transition q_j (steps M₁ c j).tape.read).nextState =
      MachineState.halted HaltState.accept := by
    have h : (step M₁ (steps M₁ c j)).state = MachineState.halted HaltState.accept := h_acc1
    rw [h_step_M₁] at h; exact h
  have h_seq_j1 : steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ (j + 1) =
      ⟨MachineState.running (liftFinRight n M₂.start), (steps M₁ c (j + 1)).tape⟩ := by
    show step (seq M₁ M₂) (steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ j) = _
    rw [h_match_j, hq_j]
    show step (seq M₁ M₂)
          ⟨MachineState.running (liftFinLeft m q_j), (steps M₁ c j).tape⟩ = _
    rw [step_seq_redirect M₁ M₂ q_j (steps M₁ c j).tape h_acc_at]
    have h_step_eq : steps M₁ c (j + 1) = step M₁ (steps M₁ c j) := rfl
    rw [h_step_eq, h_step_M₁]
  rw [h_tape1] at h_seq_j1
  exact h_seq_j1

/-- **Running-invariant version of `steps_seq_chain_tape`.** If `M₁` is
    running for all `i ≤ j` and halt-accepts at `j + 1` leaving `tmid`,
    and `M₂` (from `tmid`) is running for all `i < k`, then `seq M₁ M₂` is
    running for all `i ≤ j + k` (every step strictly before the composite
    halt at `j + 1 + k`). Supplies the body running invariant that
    `loop_with_exit_runs_body_then_loops` needs. -/
theorem steps_seq_chain_running {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (c : Config n) (tmid : Tape) (j k : Nat)
    (h_run1 : ∀ i ≤ j, ∃ q, (steps M₁ c i).state = MachineState.running q)
    (h_acc1 : (steps M₁ c (j + 1)).state = MachineState.halted HaltState.accept)
    (h_tape1 : (steps M₁ c (j + 1)).tape = tmid)
    (h_run2 : ∀ i < k, ∃ q,
      (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ i).state = MachineState.running q) :
    ∀ i ≤ j + k, ∃ q,
      (steps (seq M₁ M₂) ⟨liftStateLeft m c.state, c.tape⟩ i).state =
        MachineState.running q := by
  intro i hi
  rcases Nat.lt_or_ge i (j + 1) with h_lt | h_ge
  · have h_le : i ≤ j := by omega
    rw [steps_seq_left_match M₁ M₂ c i (fun i' hi' => h_run1 i' (Nat.le_trans hi' h_le))]
    obtain ⟨q, hq⟩ := h_run1 i h_le
    exact ⟨liftFinLeft m q, by rw [hq]; rfl⟩
  · obtain ⟨mm, hmm⟩ : ∃ mm, i = (j + 1) + mm := ⟨i - (j + 1), by omega⟩
    have h_mm_lt : mm < k := by omega
    rw [hmm, steps_add, steps_seq_redirect_config M₁ M₂ c tmid j h_run1 h_acc1 h_tape1,
        show (⟨MachineState.running (liftFinRight n M₂.start), tmid⟩ : Config (n + m)) =
            ⟨liftStateRight n (⟨MachineState.running M₂.start, tmid⟩ : Config m).state,
             (⟨MachineState.running M₂.start, tmid⟩ : Config m).tape⟩ from rfl,
        steps_seq_right_match M₁ M₂ ⟨MachineState.running M₂.start, tmid⟩ mm]
    obtain ⟨q, hq⟩ := h_run2 mm h_mm_lt
    exact ⟨liftFinRight n q, by rw [hq]; rfl⟩

/-- **Combined seq fold: final config + running invariant** (one
    consistent step count `j + 1 + k`). Packages `steps_seq_chain_tape'`
    and `steps_seq_chain_running` so a multi-stage gadget can carry both
    its tape post-condition and its running invariant up the fold — which
    is exactly what feeding `loop_with_exit_runs_body_then_loops`
    requires of the loop body. -/
theorem steps_seq_chain_full {n m : Nat} (M₁ : TM n) (M₂ : TM m)
    (t tmid tfin : Tape) (j k : Nat)
    (h_run1 : ∀ i ≤ j, ∃ q,
      (steps M₁ ⟨MachineState.running M₁.start, t⟩ i).state = MachineState.running q)
    (h_acc1 : (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j + 1)).state =
                MachineState.halted HaltState.accept)
    (h_tape1 : (steps M₁ ⟨MachineState.running M₁.start, t⟩ (j + 1)).tape = tmid)
    (h_acc2 : (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ k).state =
                MachineState.halted HaltState.accept)
    (h_tape2 : (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ k).tape = tfin)
    (h_run2 : ∀ i < k, ∃ q,
      (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ i).state = MachineState.running q) :
    steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ (j + 1 + k)
        = ⟨MachineState.halted HaltState.accept, tfin⟩ ∧
    ∀ i ≤ j + k, ∃ q,
      (steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ i).state =
        MachineState.running q :=
  ⟨steps_seq_chain_tape' M₁ M₂ t tmid tfin j k h_run1 h_acc1 h_tape1 h_acc2 h_tape2,
   steps_seq_chain_running M₁ M₂ ⟨MachineState.running M₁.start, t⟩ tmid j k
     h_run1 h_acc1 h_tape1 h_run2⟩

-- ============================================================================
-- Section 8: prependKZeros gadget (foundation for SMN's counterPrepender)
-- ============================================================================

/-- **`prependKZeros K`**: a TM with `K + 1` running states that walks
    left `K` times writing a zero each time, ending with head at the
    leftmost prepended zero (halt-accepted).

    For `K = 0`: a single-state TM that halt-accepts immediately
    (no-op).

    For `K ≥ 1`: a `K + 1`-state TM following the protocol:
    - State `0` (init): preserve current symbol, move left, go to
      state `1`. (This is the only step that does NOT write a zero —
      it preserves whatever is at the input's position 0.)
    - States `1..K-1` (intermediate): write zero, move left, go to
      next state.
    - State `K` (final): write zero, stay, halt-accept.

    Total step count: `K + 1` steps (1 step when `K = 0`).

    Used as a building block for the runtime-K counter-prepender in
    SMN: the runtime version composes copies of this gadget (or
    similar) under the control of a dynamic counter. -/
def prependKZeros (K : Nat) : TM (K + 1) where
  start := ⟨0, Nat.zero_lt_succ K⟩
  transition := fun q r =>
    if h_final : q.val = K then
      { nextState := MachineState.halted HaltState.accept
        write := if K = 0 then r else Symbol.zero
        move := Direction.stay }
    else if h_init : q.val = 0 then
      have hK : 0 < K := by
        cases h_K : K with
        | zero => exact absurd h_K (fun hK0 => h_final (h_init.trans hK0.symm))
        | succ _ => omega
      { nextState := MachineState.running ⟨1, by omega⟩
        write := r
        move := Direction.left }
    else
      have h_lt : q.val < K := by
        have h := q.isLt
        omega
      { nextState := MachineState.running ⟨q.val + 1, by omega⟩
        write := Symbol.zero
        move := Direction.left }

/-- **`prependKZeros 0`** is a one-step halt-accept (preserves the
    input symbol, no tape modification). -/
theorem prependKZeros_zero_step_accept (x : BitString) :
    (steps (prependKZeros 0) (initConfig (prependKZeros 0) x) 1).state =
      MachineState.halted HaltState.accept := by
  show (step (prependKZeros 0) (initConfig (prependKZeros 0) x)).state =
        MachineState.halted HaltState.accept
  unfold step initConfig
  show (let tr := (prependKZeros 0).transition (prependKZeros 0).start (initTape x).read
        ({ state := tr.nextState
           tape := applyMove ((initTape x).write tr.write) tr.move } : Config 1)).state =
        MachineState.halted HaltState.accept
  -- For K = 0, the start state q = ⟨0, _⟩ has q.val = 0 = K. The "final" branch fires.
  simp [prependKZeros]

-- ============================================================================
-- Section 9: walkRightToBlank gadget
-- ============================================================================

/-- **`walkRightToBlank`**: a single-state TM that walks right,
    preserving each `zero`/`one` symbol it reads, until it reads a
    `blank` — at which point it halt-accepts (without further
    modification).

    Behavior on input `x` (BitString):
    - If `x = []`: initial head is `blank`, so the TM halts in 1 step
      with the tape unchanged.
    - If `x ≠ []`: the TM walks right past every input symbol (all of
      which are `zero`/`one` via `bitToSymbol`), then encounters the
      trailing `blank` past the input and halts. Total steps: `|x| + 1`
      (one per input symbol, plus one to halt on the blank).

    Used as a "find end of input" primitive in the runtime
    counter-prepender. -/
def walkRightToBlank : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    match r with
    | Symbol.blank =>
        { nextState := MachineState.halted HaltState.accept
          write := Symbol.blank
          move := Direction.stay }
    | Symbol.zero =>
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.zero
          move := Direction.right }
    | Symbol.one =>
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.one
          move := Direction.right }
    | Symbol.mark =>
        -- WTF Wave 2: mark is treated as a non-blank (like zero/one)
        -- so walkRightToBlank skips past mark cells. This keeps the
        -- "halt only at blank" semantics consistent with mark being
        -- a "data" symbol distinct from blank.
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.mark
          move := Direction.right }

/-- One step of `walkRightToBlank` when the head reads `blank`:
    halt-accept, no tape modification. -/
theorem step_walkRightToBlank_blank (t : Tape) (h : t.head = Symbol.blank) :
    step walkRightToBlank { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  show (let tr := walkRightToBlank.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) =
        { state := MachineState.halted HaltState.accept, tape := t }
  have h_read : t.read = Symbol.blank := h
  rw [h_read]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write Symbol.blank) Direction.stay } : Config 1) =
        { state := MachineState.halted HaltState.accept, tape := t }
  show ({ state := MachineState.halted HaltState.accept
          tape := t.write Symbol.blank } : Config 1) = _
  -- t.write t.head = t (write_read theorem)
  have h_write : t.write Symbol.blank = t := by
    rw [← h]
    exact Tape.write_read t
  rw [h_write]

/-- `walkRightToBlank` halts in 1 step on an empty input
    (initTape has head = blank). -/
theorem walkRightToBlank_empty_input :
    (steps walkRightToBlank (initConfig walkRightToBlank []) 1).state =
      MachineState.halted HaltState.accept := by
  show (step walkRightToBlank
          { state := MachineState.running walkRightToBlank.start
            tape := initTape [] }).state =
        MachineState.halted HaltState.accept
  show (step walkRightToBlank
          { state := MachineState.running ⟨0, by omega⟩
            tape := initTape [] }).state =
        MachineState.halted HaltState.accept
  rw [step_walkRightToBlank_blank (initTape []) rfl]

/-- One step of `walkRightToBlank` when the head reads `zero`:
    preserve, move right, stay running. -/
theorem step_walkRightToBlank_zero (t : Tape) (h : t.head = Symbol.zero) :
    step walkRightToBlank { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩
        tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := walkRightToBlank.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.zero from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.zero) Direction.right } : Config 1) = _
  have h_write : t.write Symbol.zero = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]
  rfl

/-- One step of `walkRightToBlank` when the head reads `one`:
    preserve, move right, stay running. -/
theorem step_walkRightToBlank_one (t : Tape) (h : t.head = Symbol.one) :
    step walkRightToBlank { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩
        tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := walkRightToBlank.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.one from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.one) Direction.right } : Config 1) = _
  have h_write : t.write Symbol.one = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]
  rfl

/-- One step of `walkRightToBlank` when the head reads `mark`:
    preserve, move right, stay running (Wave 2 semantic — mark is
    a non-blank). -/
theorem step_walkRightToBlank_mark (t : Tape) (h : t.head = Symbol.mark) :
    step walkRightToBlank { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩
        tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := walkRightToBlank.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.mark) Direction.right } : Config 1) = _
  have h_write : t.write Symbol.mark = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]
  rfl

/-- Unified single-step: at a non-blank head, walkRightToBlank
    moves right preserving the symbol. -/
theorem step_walkRightToBlank_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step walkRightToBlank { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  cases h_head : t.head with
  | zero => exact step_walkRightToBlank_zero t h_head
  | one => exact step_walkRightToBlank_one t h_head
  | blank => exact absurd h_head h
  | mark => exact step_walkRightToBlank_mark t h_head

/-- **Multi-step accept for walkRightToBlank from an arbitrary config.**

    If the head is non-blank and the right side contains only non-blank
    symbols, walkRightToBlank halt-accepts after exactly `right.length + 2`
    steps (one per non-blank cell plus the final halt step).

    Proof by induction on the right list. -/
theorem walkRightToBlank_acceptsAt {left : List Symbol} {head : Symbol}
    (right : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_right_nonblank : ∀ s ∈ right, s ≠ Symbol.blank) :
    (steps walkRightToBlank
        ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
        (right.length + 2)).state = MachineState.halted HaltState.accept := by
  induction right generalizing left head with
  | nil =>
      -- right = []. 2 steps: nonblank → move right (now at blank); blank → halt.
      show (step walkRightToBlank
              (step walkRightToBlank
                ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, []⟩⟩)).state =
            MachineState.halted HaltState.accept
      have h_step1 :=
        step_walkRightToBlank_nonblank ⟨left, head, []⟩ h_head_nonblank
      show (step walkRightToBlank (step walkRightToBlank _)).state = _
      rw [h_step1]
      -- After 1 step: tape = ⟨head :: left, blank, []⟩ (moveRight on empty right).
      -- step 2: blank head → halt.
      have h_moveRight :
          (⟨left, head, []⟩ : Tape).moveRight =
            ⟨head :: left, Symbol.blank, []⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight]
      exact congrArg Config.state
        (step_walkRightToBlank_blank ⟨head :: left, Symbol.blank, []⟩ rfl)
  | cons r rest ih =>
      -- right = r :: rest. r is non-blank (from hypothesis).
      have h_r_nonblank : r ≠ Symbol.blank :=
        h_right_nonblank r (by simp)
      have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
        fun s hs => h_right_nonblank s (by simp [hs])
      -- Step 1: nonblank → move right. New tape = ⟨head :: left, r, rest⟩.
      have h_step1 :=
        step_walkRightToBlank_nonblank ⟨left, head, r :: rest⟩ h_head_nonblank
      have h_moveRight :
          (⟨left, head, r :: rest⟩ : Tape).moveRight =
            ⟨head :: left, r, rest⟩ := by
        simp [Tape.moveRight]
      -- Expand the (rest.length + 3)-step expression via steps_add.
      show (steps walkRightToBlank
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, r :: rest⟩⟩
              (rest.length + 1 + 2)).state = _
      have h_eq : rest.length + 1 + 2 = 1 + (rest.length + 2) := by omega
      rw [h_eq]
      rw [steps_add]
      show (steps walkRightToBlank
              (step walkRightToBlank
                ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, r :: rest⟩⟩)
              (rest.length + 2)).state = _
      rw [h_step1, h_moveRight]
      exact ih (left := head :: left) (head := r) h_r_nonblank h_rest_nonblank

/-- **`walkRightToBlank` tape post-condition**: from a config with
    non-blank head and non-blank right side, after `right.length + 2`
    steps the tape is `⟨right.reverse ++ [head] ++ left, blank, []⟩`.
    Mirrors `walkRightToBlank_acceptsAt`'s induction structure.

    This is the load-bearing post-condition for chaining
    walkRightToBlank with downstream gadgets — it pins down the exact
    tape state that the next stage receives. -/
theorem walkRightToBlank_tape_at {left : List Symbol} {head : Symbol}
    (right : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_right_nonblank : ∀ s ∈ right, s ≠ Symbol.blank) :
    (steps walkRightToBlank
        ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
        (right.length + 2)).tape =
      ⟨right.reverse ++ [head] ++ left, Symbol.blank, []⟩ := by
  induction right generalizing left head with
  | nil =>
      show (step walkRightToBlank
              (step walkRightToBlank
                ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, []⟩⟩)).tape =
            _
      have h_step1 :=
        step_walkRightToBlank_nonblank ⟨left, head, []⟩ h_head_nonblank
      rw [h_step1]
      have h_moveRight :
          (⟨left, head, []⟩ : Tape).moveRight =
            ⟨head :: left, Symbol.blank, []⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight]
      have h_step2 :=
        step_walkRightToBlank_blank ⟨head :: left, Symbol.blank, []⟩ rfl
      rw [h_step2]
      rfl
  | cons r rest ih =>
      have h_r_nonblank : r ≠ Symbol.blank :=
        h_right_nonblank r (by simp)
      have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
        fun s hs => h_right_nonblank s (by simp [hs])
      have h_step1 :=
        step_walkRightToBlank_nonblank ⟨left, head, r :: rest⟩ h_head_nonblank
      have h_moveRight :
          (⟨left, head, r :: rest⟩ : Tape).moveRight =
            ⟨head :: left, r, rest⟩ := by
        simp [Tape.moveRight]
      show (steps walkRightToBlank
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, r :: rest⟩⟩
              (rest.length + 1 + 2)).tape = _
      have h_eq : rest.length + 1 + 2 = 1 + (rest.length + 2) := by omega
      rw [h_eq, steps_add]
      show (steps walkRightToBlank
              (step walkRightToBlank
                ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, r :: rest⟩⟩)
              (rest.length + 2)).tape = _
      rw [h_step1, h_moveRight]
      rw [ih (left := head :: left) (head := r) h_r_nonblank h_rest_nonblank]
      simp [List.reverse_cons, List.append_assoc]

/-- **`walkRightToBlank` running invariant**: from a config with
    non-blank head and all-non-blank right side of length ≥ i - 1
    (precisely: `i ≤ right.length + 1`), after `i` steps the machine
    is still running at state 0. This matches `walkRightToBlank_acceptsAt`:
    halt occurs at `right.length + 2`, so running holds for the prior
    `right.length + 1` steps. -/
theorem walkRightToBlank_running_at (i : Nat) :
    ∀ (left right : List Symbol) (head : Symbol),
      head ≠ Symbol.blank →
      (∀ s ∈ right, s ≠ Symbol.blank) →
      i ≤ right.length + 1 →
      (steps walkRightToBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
          i).state = MachineState.running ⟨0, by omega⟩ := by
  induction i with
  | zero =>
      intros _ _ _ _ _ _
      rfl
  | succ k ih =>
      intros left right head h_head_nonblank h_right_nonblank h_le
      -- After step 1: ⟨head :: left, (right.head or blank), right.tail⟩.
      -- If right = []: new tape = ⟨head::left, blank, []⟩, state running 0.
      --   For k = 0: state running. For k ≥ 1: blank head halts → broken.
      --   But h_le : k + 1 ≤ 0 + 1 = 1, so k = 0.
      -- If right = r :: rest: new tape = ⟨head::left, r, rest⟩.
      --   Apply IH with new head r non-blank, new right rest, k ≤ rest.length + 1.
      have h_step1 :=
        step_walkRightToBlank_nonblank ⟨left, head, right⟩ h_head_nonblank
      show (steps walkRightToBlank
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
              (k + 1)).state =
            MachineState.running ⟨0, by omega⟩
      rw [show k + 1 = 1 + k from by omega, steps_add]
      show (steps walkRightToBlank
              (step walkRightToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨left, head, right⟩⟩) k).state = _
      rw [h_step1]
      cases right with
      | nil =>
          -- k + 1 ≤ 0 + 1, so k = 0.
          have h_k : k = 0 := by
            have h_len : ([] : List Symbol).length = 0 := rfl
            rw [h_len] at h_le
            omega
          subst h_k
          -- (⟨left, head, []⟩ : Tape).moveRight = ⟨head :: left, blank, []⟩
          have h_moveRight :
              (⟨left, head, []⟩ : Tape).moveRight =
                ⟨head :: left, Symbol.blank, []⟩ := by
            simp [Tape.moveRight]
          rw [h_moveRight]
          rfl
      | cons r rest =>
          have h_r_nonblank : r ≠ Symbol.blank :=
            h_right_nonblank r (by simp)
          have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
            fun s hs => h_right_nonblank s (by simp [hs])
          have h_k_le : k ≤ rest.length + 1 := by
            have h_len : (r :: rest).length = rest.length + 1 := by simp
            rw [h_len] at h_le
            omega
          have h_moveRight :
              (⟨left, head, r :: rest⟩ : Tape).moveRight =
                ⟨head :: left, r, rest⟩ := by
            simp [Tape.moveRight]
          rw [h_moveRight]
          exact ih (head :: left) rest r h_r_nonblank h_rest_nonblank h_k_le

/-- `bitToSymbol` never produces `blank`. -/
private theorem bitToSymbol_ne_blank (b : PNP.Strings.Bit) :
    bitToSymbol b ≠ Symbol.blank := by
  cases b <;> simp [bitToSymbol]

/-- Every symbol in `x.map bitToSymbol` is non-blank. -/
private theorem map_bitToSymbol_no_blank (x : BitString) :
    ∀ s ∈ x.map bitToSymbol, s ≠ Symbol.blank := by
  intro s hs
  rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
  exact bitToSymbol_ne_blank b

/-- **`walkRightToBlank` halts on every BitString input** in exactly
    `x.length + 1` steps.

    Combined with `walkRightToBlank_empty_input` (for the `x = []` base
    case, where it's still `x.length + 1 = 1` step), this gives the
    uniform step count for the "find end of input" gadget. -/
theorem walkRightToBlank_acceptsAt_bitstring (x : BitString) :
    (steps walkRightToBlank (initConfig walkRightToBlank x) (x.length + 1)).state =
      MachineState.halted HaltState.accept := by
  cases x with
  | nil => exact walkRightToBlank_empty_input
  | cons b xs =>
      -- initTape (b :: xs) = ⟨[], bitToSymbol b, xs.map bitToSymbol⟩.
      -- (b :: xs).length + 1 = xs.length + 2.
      show (steps walkRightToBlank
              { state := MachineState.running walkRightToBlank.start
                tape := initTape (b :: xs) } (xs.length + 1 + 1)).state =
            MachineState.halted HaltState.accept
      show (steps walkRightToBlank
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨[], bitToSymbol b, xs.map bitToSymbol⟩⟩ (xs.length + 2)).state =
            MachineState.halted HaltState.accept
      have h_xs_length : (xs.map bitToSymbol).length = xs.length := by
        simp [List.length_map]
      rw [← h_xs_length]
      exact walkRightToBlank_acceptsAt
        (xs.map bitToSymbol)
        (bitToSymbol_ne_blank b)
        (map_bitToSymbol_no_blank xs)

/-- **`acceptsIn` form**: `walkRightToBlank` accepts every BitString
    in `≤ x.length + 1` steps. -/
theorem walkRightToBlank_acceptsIn (x : BitString) :
    acceptsIn walkRightToBlank x (x.length + 1) :=
  ⟨x.length + 1, Nat.le_refl _, walkRightToBlank_acceptsAt_bitstring x⟩

-- ============================================================================
-- Section 10: walkLeftToBlank gadget (mirror of walkRightToBlank)
-- ============================================================================

/-- **`walkLeftToBlank`**: a single-state TM that walks left,
    preserving each `zero`/`one` symbol it reads, until it reads a
    `blank` — at which point it halt-accepts.

    Behavior is the mirror of `walkRightToBlank`. Used for "walk back
    to the start of x" patterns in runtime counter machines: after
    `walkRightToBlank` puts the head past the end of input, applying
    `walkLeftToBlank` walks the head back through the input symbols
    (which sit on the left side of the tape) until hitting the blank
    that originally preceded the input. -/
def walkLeftToBlank : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    match r with
    | Symbol.blank =>
        { nextState := MachineState.halted HaltState.accept
          write := Symbol.blank
          move := Direction.stay }
    | Symbol.zero =>
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.zero
          move := Direction.left }
    | Symbol.one =>
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.one
          move := Direction.left }
    | Symbol.mark =>
        -- WTF Wave 2: mark treated as non-blank (skip past it).
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.mark
          move := Direction.left }

/-- One step of `walkLeftToBlank` at `blank`: halt-accept. -/
theorem step_walkLeftToBlank_blank (t : Tape) (h : t.head = Symbol.blank) :
    step walkLeftToBlank { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  show (let tr := walkLeftToBlank.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write Symbol.blank) Direction.stay } : Config 1) = _
  show ({ state := MachineState.halted HaltState.accept
          tape := t.write Symbol.blank } : Config 1) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]

/-- One step of `walkLeftToBlank` at non-blank: preserve, move left. -/
theorem step_walkLeftToBlank_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step walkLeftToBlank { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftToBlank.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 1) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftToBlank.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 1) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftToBlank.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.left } : Config 1) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl

/-- **Multi-step accept for walkLeftToBlank from an arbitrary config.**

    If the head is non-blank and the left side contains only non-blank
    symbols, walkLeftToBlank halt-accepts after exactly `left.length + 2`
    steps. Proof by induction on the left list (mirror of
    `walkRightToBlank_acceptsAt`). -/
theorem walkLeftToBlank_acceptsAt {right : List Symbol} {head : Symbol}
    (left : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_left_nonblank : ∀ s ∈ left, s ≠ Symbol.blank) :
    (steps walkLeftToBlank
        ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
        (left.length + 2)).state = MachineState.halted HaltState.accept := by
  induction left generalizing right head with
  | nil =>
      -- left = []. 2 steps.
      show (step walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩, ⟨[], head, right⟩⟩)).state =
            MachineState.halted HaltState.accept
      have h_step1 :=
        step_walkLeftToBlank_nonblank ⟨[], head, right⟩ h_head_nonblank
      rw [h_step1]
      have h_moveLeft :
          (⟨[], head, right⟩ : Tape).moveLeft =
            ⟨[], Symbol.blank, head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact congrArg Config.state
        (step_walkLeftToBlank_blank ⟨[], Symbol.blank, head :: right⟩ rfl)
  | cons l rest ih =>
      have h_l_nonblank : l ≠ Symbol.blank :=
        h_left_nonblank l (by simp)
      have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
        fun s hs => h_left_nonblank s (by simp [hs])
      have h_step1 :=
        step_walkLeftToBlank_nonblank ⟨l :: rest, head, right⟩ h_head_nonblank
      have h_moveLeft :
          (⟨l :: rest, head, right⟩ : Tape).moveLeft =
            ⟨rest, l, head :: right⟩ := by
        simp [Tape.moveLeft]
      show (steps walkLeftToBlank
              ⟨MachineState.running ⟨0, by omega⟩, ⟨l :: rest, head, right⟩⟩
              (rest.length + 1 + 2)).state = _
      have h_eq : rest.length + 1 + 2 = 1 + (rest.length + 2) := by omega
      rw [h_eq, steps_add]
      show (steps walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩, ⟨l :: rest, head, right⟩⟩)
              (rest.length + 2)).state = _
      rw [h_step1, h_moveLeft]
      exact ih (right := head :: right) (head := l) h_l_nonblank h_rest_nonblank

/-- **`walkLeftToBlank` tape post-condition**: mirror of
    `walkRightToBlank_tape_at`. After `left.length + 2` steps from
    ⟨left, head, right⟩ (non-blank head and left), the tape is
    ⟨[], blank, head :: left ++ right⟩.

    Wait — that's not quite right: the original left list reverses
    onto the right, but the leftmost cell becomes the blank halt cell.
    Concretely: starting tape ⟨[l_{n-1}, ..., l_0], head, right⟩ (left
    list is written innermost-first), after each step we move left,
    consuming one left cell into the right side. After n+1 steps the
    head is at the blank position one past the leftmost l_0. Step n+2
    halts. -/
theorem walkLeftToBlank_tape_at {right : List Symbol} {head : Symbol}
    (left : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_left_nonblank : ∀ s ∈ left, s ≠ Symbol.blank) :
    (steps walkLeftToBlank
        ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
        (left.length + 2)).tape =
      ⟨[], Symbol.blank, left.reverse ++ [head] ++ right⟩ := by
  induction left generalizing right head with
  | nil =>
      show (step walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩, ⟨[], head, right⟩⟩)).tape =
            _
      have h_step1 :=
        step_walkLeftToBlank_nonblank ⟨[], head, right⟩ h_head_nonblank
      rw [h_step1]
      have h_moveLeft :
          (⟨[], head, right⟩ : Tape).moveLeft =
            ⟨[], Symbol.blank, head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      have h_step2 :=
        step_walkLeftToBlank_blank ⟨[], Symbol.blank, head :: right⟩ rfl
      rw [h_step2]
      rfl
  | cons l rest ih =>
      have h_l_nonblank : l ≠ Symbol.blank :=
        h_left_nonblank l (by simp)
      have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
        fun s hs => h_left_nonblank s (by simp [hs])
      have h_step1 :=
        step_walkLeftToBlank_nonblank ⟨l :: rest, head, right⟩ h_head_nonblank
      have h_moveLeft :
          (⟨l :: rest, head, right⟩ : Tape).moveLeft =
            ⟨rest, l, head :: right⟩ := by
        simp [Tape.moveLeft]
      show (steps walkLeftToBlank
              ⟨MachineState.running ⟨0, by omega⟩, ⟨l :: rest, head, right⟩⟩
              (rest.length + 1 + 2)).tape = _
      have h_eq : rest.length + 1 + 2 = 1 + (rest.length + 2) := by omega
      rw [h_eq, steps_add]
      show (steps walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩, ⟨l :: rest, head, right⟩⟩)
              (rest.length + 2)).tape = _
      rw [h_step1, h_moveLeft]
      rw [ih (right := head :: right) (head := l) h_l_nonblank h_rest_nonblank]
      simp [List.reverse_cons, List.append_assoc]

/-- **`walkLeftToBlank` tape post-condition halting at an INTERIOR blank.**
    From a config with non-blank head and left side `pre ++ blank :: rest`
    where `pre` is all-non-blank, after `pre.length + 2` steps the head
    halts on that blank, having pushed `pre` (reversed) and the original
    head onto the right. Needed for Phase 1's return navigation, where the
    walk must stop at the consumed-x region rather than run to the tape
    end (the existing `walkLeftToBlank_tape_at` assumes the whole side is
    non-blank). -/
theorem walkLeftToBlank_interior_tape_at {right : List Symbol} {head : Symbol}
    (pre rest : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_pre_nonblank : ∀ s ∈ pre, s ≠ Symbol.blank) :
    (steps walkLeftToBlank
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨pre ++ Symbol.blank :: rest, head, right⟩⟩
        (pre.length + 2)).tape =
      ⟨rest, Symbol.blank, pre.reverse ++ head :: right⟩ := by
  induction pre generalizing right head with
  | nil =>
      show (step walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨[] ++ Symbol.blank :: rest, head, right⟩⟩)).tape = _
      show (step walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨Symbol.blank :: rest, head, right⟩⟩)).tape = _
      rw [step_walkLeftToBlank_nonblank ⟨Symbol.blank :: rest, head, right⟩ h_head_nonblank]
      have h_moveLeft :
          (⟨Symbol.blank :: rest, head, right⟩ : Tape).moveLeft =
            ⟨rest, Symbol.blank, head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft, step_walkLeftToBlank_blank ⟨rest, Symbol.blank, head :: right⟩ rfl]
      rfl
  | cons p ps ih =>
      have h_p_nonblank : p ≠ Symbol.blank := h_pre_nonblank p (by simp)
      have h_ps_nonblank : ∀ s ∈ ps, s ≠ Symbol.blank :=
        fun s hs => h_pre_nonblank s (by simp [hs])
      show (steps walkLeftToBlank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨(p :: ps) ++ Symbol.blank :: rest, head, right⟩⟩
              (ps.length + 1 + 2)).tape = _
      show (steps walkLeftToBlank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨p :: (ps ++ Symbol.blank :: rest), head, right⟩⟩
              (ps.length + 1 + 2)).tape = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change (steps walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨p :: (ps ++ Symbol.blank :: rest), head, right⟩⟩)
              (ps.length + 2)).tape = _
      rw [step_walkLeftToBlank_nonblank
            ⟨p :: (ps ++ Symbol.blank :: rest), head, right⟩ h_head_nonblank]
      have h_moveLeft :
          (⟨p :: (ps ++ Symbol.blank :: rest), head, right⟩ : Tape).moveLeft =
            ⟨ps ++ Symbol.blank :: rest, p, head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft, ih (right := head :: right) (head := p) h_p_nonblank h_ps_nonblank]
      congr 1
      simp [List.reverse_cons, List.append_assoc]

/-- **`walkLeftToBlank` halt at an INTERIOR blank — accept.** Companion to
    `walkLeftToBlank_interior_tape_at`: the machine halt-accepts after
    `pre.length + 2` steps. -/
theorem walkLeftToBlank_interior_acceptsAt {right : List Symbol} {head : Symbol}
    (pre rest : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_pre_nonblank : ∀ s ∈ pre, s ≠ Symbol.blank) :
    (steps walkLeftToBlank
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨pre ++ Symbol.blank :: rest, head, right⟩⟩
        (pre.length + 2)).state = MachineState.halted HaltState.accept := by
  induction pre generalizing right head with
  | nil =>
      show (step walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨[] ++ Symbol.blank :: rest, head, right⟩⟩)).state = _
      show (step walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨Symbol.blank :: rest, head, right⟩⟩)).state = _
      rw [step_walkLeftToBlank_nonblank ⟨Symbol.blank :: rest, head, right⟩ h_head_nonblank]
      have h_moveLeft :
          (⟨Symbol.blank :: rest, head, right⟩ : Tape).moveLeft =
            ⟨rest, Symbol.blank, head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact congrArg Config.state
        (step_walkLeftToBlank_blank ⟨rest, Symbol.blank, head :: right⟩ rfl)
  | cons p ps ih =>
      have h_p_nonblank : p ≠ Symbol.blank := h_pre_nonblank p (by simp)
      have h_ps_nonblank : ∀ s ∈ ps, s ≠ Symbol.blank :=
        fun s hs => h_pre_nonblank s (by simp [hs])
      show (steps walkLeftToBlank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨p :: (ps ++ Symbol.blank :: rest), head, right⟩⟩
              (ps.length + 1 + 2)).state = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change (steps walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨p :: (ps ++ Symbol.blank :: rest), head, right⟩⟩)
              (ps.length + 2)).state = _
      rw [step_walkLeftToBlank_nonblank
            ⟨p :: (ps ++ Symbol.blank :: rest), head, right⟩ h_head_nonblank]
      have h_moveLeft :
          (⟨p :: (ps ++ Symbol.blank :: rest), head, right⟩ : Tape).moveLeft =
            ⟨ps ++ Symbol.blank :: rest, p, head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact ih (right := head :: right) (head := p) h_p_nonblank h_ps_nonblank

/-- **`walkLeftToBlank` halt at an INTERIOR blank — running invariant.**
    For all `i ≤ pre.length + 1`, still running at state 0 (halt at
    `pre.length + 2`). -/
theorem walkLeftToBlank_interior_running_at (i : Nat) :
    ∀ (right : List Symbol) (pre rest : List Symbol) (head : Symbol),
      head ≠ Symbol.blank →
      (∀ s ∈ pre, s ≠ Symbol.blank) →
      i ≤ pre.length + 1 →
      (steps walkLeftToBlank
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨pre ++ Symbol.blank :: rest, head, right⟩⟩
          i).state = MachineState.running ⟨0, by omega⟩ := by
  induction i with
  | zero => intros; rfl
  | succ k ih =>
      intros right pre rest head h_head_nonblank h_pre_nonblank h_le
      rw [show k + 1 = 1 + k from by omega, steps_add]
      show (steps walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨pre ++ Symbol.blank :: rest, head, right⟩⟩) k).state = _
      rw [step_walkLeftToBlank_nonblank
            ⟨pre ++ Symbol.blank :: rest, head, right⟩ h_head_nonblank]
      cases pre with
      | nil =>
          have h_k : k = 0 := by simpa using h_le
          subst h_k
          have h_moveLeft :
              (⟨[] ++ Symbol.blank :: rest, head, right⟩ : Tape).moveLeft =
                ⟨rest, Symbol.blank, head :: right⟩ := by
            simp [Tape.moveLeft]
          rw [h_moveLeft]
          rfl
      | cons p ps =>
          have h_p_nonblank : p ≠ Symbol.blank := h_pre_nonblank p (by simp)
          have h_ps_nonblank : ∀ s ∈ ps, s ≠ Symbol.blank :=
            fun s hs => h_pre_nonblank s (by simp [hs])
          have h_moveLeft :
              (⟨(p :: ps) ++ Symbol.blank :: rest, head, right⟩ : Tape).moveLeft =
                ⟨ps ++ Symbol.blank :: rest, p, head :: right⟩ := by
            simp [Tape.moveLeft]
          rw [h_moveLeft]
          exact ih (head :: right) ps rest p h_p_nonblank h_ps_nonblank
            (by simp at h_le ⊢; omega)

/-- **`walkLeftToBlank` running invariant**: mirror of
    `walkRightToBlank_running_at`. From a config with non-blank head
    and all-non-blank left side of length ≥ i - 1 (precisely:
    `i ≤ left.length + 1`), after `i` steps the machine is still
    running at state 0. -/
theorem walkLeftToBlank_running_at (i : Nat) :
    ∀ (left right : List Symbol) (head : Symbol),
      head ≠ Symbol.blank →
      (∀ s ∈ left, s ≠ Symbol.blank) →
      i ≤ left.length + 1 →
      (steps walkLeftToBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
          i).state = MachineState.running ⟨0, by omega⟩ := by
  induction i with
  | zero =>
      intros _ _ _ _ _ _
      rfl
  | succ k ih =>
      intros left right head h_head_nonblank h_left_nonblank h_le
      have h_step1 :=
        step_walkLeftToBlank_nonblank ⟨left, head, right⟩ h_head_nonblank
      show (steps walkLeftToBlank
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
              (k + 1)).state =
            MachineState.running ⟨0, by omega⟩
      rw [show k + 1 = 1 + k from by omega, steps_add]
      show (steps walkLeftToBlank
              (step walkLeftToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨left, head, right⟩⟩) k).state = _
      rw [h_step1]
      cases left with
      | nil =>
          have h_k : k = 0 := by
            have h_len : ([] : List Symbol).length = 0 := rfl
            rw [h_len] at h_le
            omega
          subst h_k
          have h_moveLeft :
              (⟨[], head, right⟩ : Tape).moveLeft =
                ⟨[], Symbol.blank, head :: right⟩ := by
            simp [Tape.moveLeft]
          rw [h_moveLeft]
          rfl
      | cons l rest =>
          have h_l_nonblank : l ≠ Symbol.blank :=
            h_left_nonblank l (by simp)
          have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
            fun s hs => h_left_nonblank s (by simp [hs])
          have h_k_le : k ≤ rest.length + 1 := by
            have h_len : (l :: rest).length = rest.length + 1 := by simp
            rw [h_len] at h_le
            omega
          have h_moveLeft :
              (⟨l :: rest, head, right⟩ : Tape).moveLeft =
                ⟨rest, l, head :: right⟩ := by
            simp [Tape.moveLeft]
          rw [h_moveLeft]
          exact ih rest (head :: right) l h_l_nonblank h_rest_nonblank h_k_le

/-- **Step-counted forward direction of `seq_accepts`.**

    Variant of `seq_accepts_of_chain` that exposes a polynomial-like
    step bound: if `M₁` halt-accepts at exactly step `j + 1` (with all
    earlier steps in running states) and `M₂` accepts from the chained
    config in `≤ k` steps, then `seq M₁ M₂` accepts `x` in `≤ j + 1 + k`
    steps. -/
theorem seq_acceptsIn_of_chain {n m : Nat} (M₁ : TM n) (M₂ : TM m) (x : BitString)
    (j : Nat)
    (h_run : ∀ i ≤ j, ∃ q, (steps M₁ (initConfig M₁ x) i).state = MachineState.running q)
    (h_acc_next : (steps M₁ (initConfig M₁ x) (j + 1)).state =
                    MachineState.halted HaltState.accept)
    (k : Nat)
    (h_M₂_acc : acceptsFromConfigIn M₂
                  { state := MachineState.running M₂.start
                    tape  := (steps M₁ (initConfig M₁ x) (j + 1)).tape } k) :
    acceptsIn (seq M₁ M₂) x (j + 1 + k) := by
  -- Mirror seq_accepts_of_chain, but track the step bound.
  have h_init_eq : initConfig (seq M₁ M₂) x =
      { state := liftStateLeft m (initConfig M₁ x).state
        tape  := (initConfig M₁ x).tape } := rfl
  have h_match_j : steps (seq M₁ M₂) (initConfig (seq M₁ M₂) x) j =
      { state := liftStateLeft m (steps M₁ (initConfig M₁ x) j).state
        tape  := (steps M₁ (initConfig M₁ x) j).tape } := by
    rw [h_init_eq]
    exact steps_seq_left_match M₁ M₂ (initConfig M₁ x) j h_run
  obtain ⟨q_j, hq_j⟩ := h_run j (Nat.le_refl j)
  have h_step_M₁ : step M₁ (steps M₁ (initConfig M₁ x) j) =
      { state := (M₁.transition q_j (steps M₁ (initConfig M₁ x) j).tape.read).nextState
        tape  := applyMove
                    ((steps M₁ (initConfig M₁ x) j).tape.write
                      (M₁.transition q_j (steps M₁ (initConfig M₁ x) j).tape.read).write)
                    (M₁.transition q_j (steps M₁ (initConfig M₁ x) j).tape.read).move } := by
    unfold step
    rw [hq_j]
  have h_acc_at_j_plus_1 :
      (M₁.transition q_j (steps M₁ (initConfig M₁ x) j).tape.read).nextState =
        MachineState.halted HaltState.accept := by
    have : (step M₁ (steps M₁ (initConfig M₁ x) j)).state =
            MachineState.halted HaltState.accept := h_acc_next
    rw [h_step_M₁] at this
    exact this
  have h_seq_j1 :
      steps (seq M₁ M₂) (initConfig (seq M₁ M₂) x) (j + 1) =
        { state := MachineState.running (liftFinRight n M₂.start)
          tape  := (steps M₁ (initConfig M₁ x) (j + 1)).tape } := by
    show step (seq M₁ M₂)
            (steps (seq M₁ M₂) (initConfig (seq M₁ M₂) x) j) = _
    rw [h_match_j, hq_j]
    show step (seq M₁ M₂)
          { state := MachineState.running (liftFinLeft m q_j)
            tape  := (steps M₁ (initConfig M₁ x) j).tape } = _
    rw [step_seq_redirect M₁ M₂ q_j (steps M₁ (initConfig M₁ x) j).tape h_acc_at_j_plus_1]
    have h_step_eq : steps M₁ (initConfig M₁ x) (j + 1) =
                      step M₁ (steps M₁ (initConfig M₁ x) j) := rfl
    rw [h_step_eq, h_step_M₁]
  -- Get J ≤ k such that M₂ accepts at exactly step J from the chained config.
  obtain ⟨J, hJ_le, hJ⟩ := h_M₂_acc
  refine ⟨j + 1 + J, by omega, ?_⟩
  rw [steps_add, h_seq_j1]
  have h_lift_eq :
      ({ state := MachineState.running (liftFinRight n M₂.start)
         tape  := (steps M₁ (initConfig M₁ x) (j + 1)).tape } : Config (n + m)) =
        { state := liftStateRight n
                      (⟨MachineState.running M₂.start,
                        (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ : Config m).state
          tape  := (⟨MachineState.running M₂.start,
                     (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ : Config m).tape } := rfl
  rw [h_lift_eq]
  rw [steps_seq_right_match M₁ M₂
        ⟨MachineState.running M₂.start, (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ J]
  show liftStateRight n
        (steps M₂ ⟨MachineState.running M₂.start,
                   (steps M₁ (initConfig M₁ x) (j + 1)).tape⟩ J).state =
      MachineState.halted HaltState.accept
  rw [hJ]
  rfl

-- ============================================================================
-- Section 11: Single-step primitives — writeAndHalt
-- ============================================================================

/-- **`writeAndHalt s d`**: a 1-state TM that writes symbol `s` at
    the head, applies move `d`, then halt-accepts.

    Useful as a "leaf" gadget in a `seq` composition for tape edits. -/
def writeAndHalt (s : Symbol) (d : Direction) : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ _ =>
    { nextState := MachineState.halted HaltState.accept
      write := s
      move  := d }

/-- `writeAndHalt s d` single-step behavior: halt-accept with the
    tape edit applied. -/
theorem step_writeAndHalt (s : Symbol) (d : Direction) (t : Tape) :
    step (writeAndHalt s d)
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := applyMove (t.write s) d } := by
  unfold step
  simp only
  show (let tr := (writeAndHalt s d).transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rfl

/-- `writeAndHalt` halts on every input in 1 step. -/
theorem writeAndHalt_accepts (s : Symbol) (d : Direction) (x : BitString) :
    (steps (writeAndHalt s d) (initConfig (writeAndHalt s d) x) 1).state =
      MachineState.halted HaltState.accept := by
  show (step (writeAndHalt s d) (initConfig (writeAndHalt s d) x)).state =
        MachineState.halted HaltState.accept
  show (step (writeAndHalt s d)
          { state := MachineState.running ⟨0, by omega⟩
            tape := initTape x }).state =
        MachineState.halted HaltState.accept
  rw [step_writeAndHalt]

-- ============================================================================
-- Section 12: counterIncrement gadget — extend an on-tape unary counter
-- ============================================================================

/-- **`counterIncrement`**: a 4-state TM that extends an on-tape unary
    counter to its right.

    **Pre-condition (input contract):** the head is at some position
    where the right side consists of `N` consecutive `zero` symbols
    followed by a `blank` (i.e., the counter is to the right of the
    head). The head's current symbol can be anything non-blank (we
    won't modify it).

    Actually for simplicity: the head is at the leftmost cell of the
    counter region (a `zero`), and to its right there are `N - 1`
    more zeros then a blank.

    **Post-condition:** the counter has `N + 1` zeros (one more added
    at the right end, in what used to be the trailing blank). The
    head returns to its original position (the leftmost zero).
    `halt-accept`.

    **Step count:** `2N + 3` steps (walk right N, write zero, walk
    left N, single move). Used by the runtime counter-prepender. -/
def counterIncrement : TM 4 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      -- State 0 (walking right): on zero/one, move right; on blank, go to 1.
      match r with
      | Symbol.blank => { nextState := MachineState.running ⟨1, by omega⟩
                          write := Symbol.blank
                          move  := Direction.stay }
      | s => { nextState := MachineState.running ⟨0, by omega⟩
               write := s
               move  := Direction.right }
    else if q.val = 1 then
      -- State 1 (at blank past counter): write zero, move right, go to 2.
      { nextState := MachineState.running ⟨2, by omega⟩
        write := Symbol.zero
        move  := Direction.right }
    else if q.val = 2 then
      -- State 2: start walking left (always).
      { nextState := MachineState.running ⟨3, by omega⟩
        write := r
        move  := Direction.left }
    else
      -- State 3 (walking left): on zero/one, move left; on blank, halt+right.
      match r with
      | Symbol.blank => { nextState := MachineState.halted HaltState.accept
                          write := Symbol.blank
                          move  := Direction.right }
      | s => { nextState := MachineState.running ⟨3, by omega⟩
               write := s
               move  := Direction.left }

/-- counterIncrement state 0 on non-blank: preserve, move right, stay in state 0. -/
theorem step_counterIncrement_state0_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step counterIncrement
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := counterIncrement.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.right } : Config 4) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := counterIncrement.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.right } : Config 4) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := counterIncrement.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.right } : Config 4) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl

/-- counterIncrement state 0 on blank: transition to state 1, no move. -/
theorem step_counterIncrement_state0_blank (t : Tape) (h : t.head = Symbol.blank) :
    step counterIncrement
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t } := by
  unfold step
  simp only
  show (let tr := counterIncrement.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.stay } : Config 4) = _
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := t.write Symbol.blank } : Config 4) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]

/-- counterIncrement state 1: write zero, move right, go to state 2. -/
theorem step_counterIncrement_state1 (t : Tape) :
    step counterIncrement
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨2, by omega⟩
        tape := (t.write Symbol.zero).moveRight } := by
  unfold step
  simp only
  show (let tr := counterIncrement.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rfl

/-- counterIncrement state 2: preserve symbol, move left, go to state 3. -/
theorem step_counterIncrement_state2 (t : Tape) :
    step counterIncrement
        { state := MachineState.running ⟨2, by omega⟩, tape := t } =
      { state := MachineState.running ⟨3, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := counterIncrement.transition ⟨2, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  show ({ state := MachineState.running ⟨3, by omega⟩
          tape := applyMove (t.write t.read) Direction.left } : Config 4) = _
  have h_write : t.write t.read = t := Tape.write_read t
  rw [h_write]; rfl

/-- counterIncrement state 3 on non-blank: preserve, move left, stay in state 3. -/
theorem step_counterIncrement_state3_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step counterIncrement
        { state := MachineState.running ⟨3, by omega⟩, tape := t } =
      { state := MachineState.running ⟨3, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := counterIncrement.transition ⟨3, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨3, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 4) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := counterIncrement.transition ⟨3, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨3, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 4) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := counterIncrement.transition ⟨3, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨3, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.left } : Config 4) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- counterIncrement state 3 on blank: halt-accept, move right. -/
theorem step_counterIncrement_state3_blank (t : Tape) (h : t.head = Symbol.blank) :
    step counterIncrement
        { state := MachineState.running ⟨3, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := counterIncrement.transition ⟨3, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 4) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- **State-0 phase multi-step for counterIncrement.** From state 0
    with head non-blank and right side consisting of non-blanks,
    after `right.length + 2` steps the TM is in state 1 (transitioned
    at the first blank past the right's non-blanks).

    Mirrors `walkRightZerosThenBlanks_state0_reaches_state1`'s
    structure. -/
theorem counterIncrement_state0_reaches_state1
    {left : List Symbol} {head : Symbol}
    (right : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_right_nonblank : ∀ s ∈ right, s ≠ Symbol.blank) :
    (steps counterIncrement
        ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
        (right.length + 2)).state = MachineState.running ⟨1, by omega⟩ := by
  induction right generalizing left head with
  | nil =>
      show (step counterIncrement
              (step counterIncrement
                ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, []⟩⟩)).state =
            MachineState.running ⟨1, by omega⟩
      have h_step1 :=
        step_counterIncrement_state0_nonblank ⟨left, head, []⟩ h_head_nonblank
      rw [h_step1]
      have h_moveRight :
          (⟨left, head, []⟩ : Tape).moveRight =
            ⟨head :: left, Symbol.blank, []⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight]
      exact congrArg Config.state
        (step_counterIncrement_state0_blank
          ⟨head :: left, Symbol.blank, []⟩ rfl)
  | cons r rest ih =>
      have h_r_nonblank : r ≠ Symbol.blank :=
        h_right_nonblank r (by simp)
      have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
        fun s hs => h_right_nonblank s (by simp [hs])
      have h_step1 :=
        step_counterIncrement_state0_nonblank ⟨left, head, r :: rest⟩ h_head_nonblank
      have h_moveRight :
          (⟨left, head, r :: rest⟩ : Tape).moveRight =
            ⟨head :: left, r, rest⟩ := by
        simp [Tape.moveRight]
      show (steps counterIncrement
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, r :: rest⟩⟩
              (rest.length + 1 + 2)).state = _
      rw [show rest.length + 1 + 2 = 1 + (rest.length + 2) from by omega,
          steps_add]
      change (steps counterIncrement
              (step counterIncrement
                ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, r :: rest⟩⟩)
              (rest.length + 2)).state = _
      rw [h_step1, h_moveRight]
      exact ih (left := head :: left) (head := r) h_r_nonblank h_rest_nonblank

/-- **State-3 phase multi-step for counterIncrement.** From state 3
    with head non-blank and left side consisting of non-blanks,
    after `left.length + 2` steps the TM halt-accepts (at the first
    blank past the left's non-blanks).

    Mirrors `walkLeftToBlank_acceptsAt`'s structure but for state 3. -/
theorem counterIncrement_state3_halts
    {right : List Symbol} {head : Symbol}
    (left : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_left_nonblank : ∀ s ∈ left, s ≠ Symbol.blank) :
    (steps counterIncrement
        ⟨MachineState.running ⟨3, by omega⟩, ⟨left, head, right⟩⟩
        (left.length + 2)).state = MachineState.halted HaltState.accept := by
  induction left generalizing right head with
  | nil =>
      show (step counterIncrement
              (step counterIncrement
                ⟨MachineState.running ⟨3, by omega⟩, ⟨[], head, right⟩⟩)).state =
            MachineState.halted HaltState.accept
      have h_step1 :=
        step_counterIncrement_state3_nonblank ⟨[], head, right⟩ h_head_nonblank
      rw [h_step1]
      have h_moveLeft :
          (⟨[], head, right⟩ : Tape).moveLeft =
            ⟨[], Symbol.blank, head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact congrArg Config.state
        (step_counterIncrement_state3_blank ⟨[], Symbol.blank, head :: right⟩ rfl)
  | cons l rest ih =>
      have h_l_nonblank : l ≠ Symbol.blank :=
        h_left_nonblank l (by simp)
      have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
        fun s hs => h_left_nonblank s (by simp [hs])
      have h_step1 :=
        step_counterIncrement_state3_nonblank ⟨l :: rest, head, right⟩ h_head_nonblank
      have h_moveLeft :
          (⟨l :: rest, head, right⟩ : Tape).moveLeft =
            ⟨rest, l, head :: right⟩ := by
        simp [Tape.moveLeft]
      show (steps counterIncrement
              ⟨MachineState.running ⟨3, by omega⟩, ⟨l :: rest, head, right⟩⟩
              (rest.length + 1 + 2)).state = _
      rw [show rest.length + 1 + 2 = 1 + (rest.length + 2) from by omega,
          steps_add]
      change (steps counterIncrement
              (step counterIncrement
                ⟨MachineState.running ⟨3, by omega⟩, ⟨l :: rest, head, right⟩⟩)
              (rest.length + 2)).state = _
      rw [h_step1, h_moveLeft]
      exact ih (right := head :: right) (head := l) h_l_nonblank h_rest_nonblank

/-- **Tape-tracking state-0 rightward walk for `counterIncrement`** over a
    `zero`-counter sitting at an *interior* position (a `blank` boundary to its
    right, with arbitrary content `R` beyond). From state 0 with the head on the
    leftmost of `k + 1` consecutive `zero`s (one under the head, `k` to the right)
    that are terminated by a `blank`, after `k + 2` steps the machine is in state 1
    sitting on that boundary `blank`, having pushed the whole counter into `left`.
    The counter cells are unchanged. Unlike `counterIncrement_state0_reaches_state1`
    this tracks the full tape and tolerates arbitrary content past the boundary. -/
theorem counterIncrement_state0_walkToBlankRep (k : Nat) (L R : List Symbol) :
    steps counterIncrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨L, Symbol.zero, List.replicate k Symbol.zero ++ Symbol.blank :: R⟩⟩
        (k + 2)
      = ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.zero :: L, Symbol.blank, R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  induction k generalizing L with
  | zero =>
      show step counterIncrement (step counterIncrement
              ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.zero, Symbol.blank :: R⟩⟩) = _
      rw [step_counterIncrement_state0_nonblank ⟨L, Symbol.zero, Symbol.blank :: R⟩ hz]
      have hm : (⟨L, Symbol.zero, Symbol.blank :: R⟩ : Tape).moveRight
              = ⟨Symbol.zero :: L, Symbol.blank, R⟩ := by simp [Tape.moveRight]
      rw [hm, step_counterIncrement_state0_blank ⟨Symbol.zero :: L, Symbol.blank, R⟩ rfl]
      simp
  | succ k ih =>
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      have hrep : (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R)
                = Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.blank :: R) := by
        rw [List.replicate_succ]; rfl
      have hstep : steps counterIncrement
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨L, Symbol.zero, List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ 1
          = ⟨MachineState.running ⟨0, by omega⟩,
              ⟨Symbol.zero :: L, Symbol.zero, List.replicate k Symbol.zero ++ Symbol.blank :: R⟩⟩ := by
        show step counterIncrement
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨L, Symbol.zero, List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ = _
        rw [hrep, step_counterIncrement_state0_nonblank
              ⟨L, Symbol.zero, Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.blank :: R)⟩ hz]
        simp [Tape.moveRight]
      rw [hstep, ih (Symbol.zero :: L)]
      simp [List.replicate_succ', List.append_assoc]

/-- **Tape-tracking state-3 leftward walk for `counterIncrement`** over a
    `zero`-counter terminated on the *left* by a `blank` boundary. From state 3 with
    the head on the rightmost of `k + 1` consecutive `zero`s (the `k` to the left
    bounded by a `blank`), after `k + 2` steps the machine halt-accepts with the head
    back on the leftmost counter cell, the counter pushed into `right`, the boundary
    `blank` now under the head's left neighbour. Mirror of
    `counterIncrement_state0_walkToBlankRep`. -/
theorem counterIncrement_state3_walkToBlankRep (k : Nat) (L R : List Symbol) :
    steps counterIncrement
        ⟨MachineState.running ⟨3, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩
        (k + 2)
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.blank :: L, Symbol.zero, List.replicate k Symbol.zero ++ R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  induction k generalizing R with
  | zero =>
      show step counterIncrement (step counterIncrement
              ⟨MachineState.running ⟨3, by omega⟩, ⟨Symbol.blank :: L, Symbol.zero, R⟩⟩) = _
      rw [step_counterIncrement_state3_nonblank ⟨Symbol.blank :: L, Symbol.zero, R⟩ hz]
      have hm : (⟨Symbol.blank :: L, Symbol.zero, R⟩ : Tape).moveLeft
              = ⟨L, Symbol.blank, Symbol.zero :: R⟩ := by simp [Tape.moveLeft]
      rw [hm, step_counterIncrement_state3_blank ⟨L, Symbol.blank, Symbol.zero :: R⟩ rfl]
      have hm2 : (⟨L, Symbol.blank, Symbol.zero :: R⟩ : Tape).moveRight
              = ⟨Symbol.blank :: L, Symbol.zero, R⟩ := by simp [Tape.moveRight]
      rw [hm2]; simp
  | succ k ih =>
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      have hrep : (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L)
                = Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.blank :: L) := by
        rw [List.replicate_succ]; rfl
      have hstep : steps counterIncrement
            ⟨MachineState.running ⟨3, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩ 1
          = ⟨MachineState.running ⟨3, by omega⟩,
              ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, Symbol.zero :: R⟩⟩ := by
        show step counterIncrement
            ⟨MachineState.running ⟨3, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩ = _
        rw [hrep, step_counterIncrement_state3_nonblank
              ⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.blank :: L), Symbol.zero, R⟩ hz]
        simp [Tape.moveLeft]
      rw [hstep, ih (Symbol.zero :: R)]
      simp [List.replicate_succ', List.append_assoc]

/-- **Packaged full run of `counterIncrement` over an interior counter slot.**
    Input: the head on the leftmost of a `zero`-counter of `k + 1` cells, bounded on
    the left by a `blank` and on the right by a `blank` (the cell the counter is
    extended into) followed by at least one further symbol `r` and content `R`.
    After `2 * k + 7` steps the machine halt-accepts: the counter has grown by one
    cell (`k + 2` zeros), the extension `blank` consumed, and the head is back on the
    leftmost counter cell. This is the `counterIncrement` analogue of
    `resetDecrement_tape` and is the "add one unit to the dest slot" half of the
    `skipJPayloadCells` relocation shuttle (`13_remote_read_design.md §10i`). -/
theorem counterIncrement_run (k : Nat) (L R : List Symbol) (r : Symbol) :
    steps counterIncrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨Symbol.blank :: L, Symbol.zero,
            List.replicate k Symbol.zero ++ Symbol.blank :: r :: R⟩⟩
        (2 * k + 7)
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.blank :: L, Symbol.zero,
            List.replicate (k + 1) Symbol.zero ++ r :: R⟩⟩ := by
  rw [show 2 * k + 7 = (k + 2) + (1 + (1 + (k + 1 + 2))) from by omega, steps_add,
      counterIncrement_state0_walkToBlankRep k (Symbol.blank :: L) (r :: R), steps_add]
  have h1 : steps counterIncrement
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L, Symbol.blank, r :: R⟩⟩ 1
      = ⟨MachineState.running ⟨2, by omega⟩,
          ⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L), r, R⟩⟩ := by
    show step counterIncrement
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L, Symbol.blank, r :: R⟩⟩ = _
    rw [step_counterIncrement_state1
          ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L, Symbol.blank, r :: R⟩]
    simp [Tape.write, Tape.moveRight]
  rw [h1, steps_add]
  have h2 : steps counterIncrement
        ⟨MachineState.running ⟨2, by omega⟩,
          ⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L), r, R⟩⟩ 1
      = ⟨MachineState.running ⟨3, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L, Symbol.zero, r :: R⟩⟩ := by
    show step counterIncrement
        ⟨MachineState.running ⟨2, by omega⟩,
          ⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L), r, R⟩⟩ = _
    rw [step_counterIncrement_state2
          ⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L), r, R⟩]
    simp [Tape.moveLeft]
  rw [h2]
  have hleft : List.replicate k Symbol.zero ++ Symbol.zero :: Symbol.blank :: L
             = List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L := by
    rw [List.replicate_succ']; simp [List.append_assoc]
  rw [hleft, counterIncrement_state3_walkToBlankRep (k + 1) L (r :: R)]

/-- **State-0 walk running invariant for `counterIncrement`:** every step
    i ≤ m + 1 during the rightward walk phase stays in state 0. -/
private theorem counterIncrement_state0_running_at :
    ∀ (m i : Nat) (L R : List Symbol), i ≤ m + 1 →
      (steps counterIncrement
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩
          i).state
        = MachineState.running ⟨0, by omega⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro m
  induction m with
  | zero =>
      intro i L R hle
      cases i with
      | zero => rfl
      | succ j =>
          have hj : j = 0 := by omega
          subst hj
          show (step counterIncrement
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨L, Symbol.zero, Symbol.blank :: R⟩⟩).state = _
          rw [step_counterIncrement_state0_nonblank ⟨L, Symbol.zero, Symbol.blank :: R⟩ hz]
  | succ m' ih =>
      intro i L R hle
      cases i with
      | zero => rfl
      | succ j =>
          rw [show j + 1 = 1 + j from by omega, steps_add]
          have hrep : List.replicate (m' + 1) Symbol.zero ++ Symbol.blank :: R
              = Symbol.zero :: (List.replicate m' Symbol.zero ++ Symbol.blank :: R) := by
            rw [List.replicate_succ]; rfl
          have hstep : steps counterIncrement
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨L, Symbol.zero,
                    List.replicate (m' + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ 1
              = ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨Symbol.zero :: L, Symbol.zero,
                    List.replicate m' Symbol.zero ++ Symbol.blank :: R⟩⟩ := by
            show step counterIncrement
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨L, Symbol.zero,
                    List.replicate (m' + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ = _
            rw [hrep, step_counterIncrement_state0_nonblank
                  ⟨L, Symbol.zero,
                    Symbol.zero :: (List.replicate m' Symbol.zero ++ Symbol.blank :: R)⟩ hz]
            simp [Tape.moveRight]
          rw [hstep]
          exact ih j (Symbol.zero :: L) R (by omega)

/-- **State-3 walk running invariant for `counterIncrement`:** every step
    i ≤ k + 1 during the leftward walk phase stays in state 3. Step k + 2
    is the terminal halt-accept. -/
private theorem counterIncrement_state3_running_at :
    ∀ (k i : Nat) (L R : List Symbol), i ≤ k + 1 →
      (steps counterIncrement
          ⟨MachineState.running ⟨3, by omega⟩,
            ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩
          i).state
        = MachineState.running ⟨3, by omega⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro k
  induction k with
  | zero =>
      intro i L R hle
      cases i with
      | zero => rfl
      | succ j =>
          have hj : j = 0 := by omega
          subst hj
          show (step counterIncrement
              ⟨MachineState.running ⟨3, by omega⟩,
                ⟨Symbol.blank :: L, Symbol.zero, R⟩⟩).state = _
          rw [step_counterIncrement_state3_nonblank ⟨Symbol.blank :: L, Symbol.zero, R⟩ hz]
  | succ k' ih =>
      intro i L R hle
      cases i with
      | zero => rfl
      | succ j =>
          rw [show j + 1 = 1 + j from by omega, steps_add]
          have hrep : List.replicate (k' + 1) Symbol.zero ++ Symbol.blank :: L
              = Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: L) := by
            rw [List.replicate_succ]; rfl
          have hstep : steps counterIncrement
                ⟨MachineState.running ⟨3, by omega⟩,
                  ⟨List.replicate (k' + 1) Symbol.zero ++ Symbol.blank :: L,
                    Symbol.zero, R⟩⟩ 1
              = ⟨MachineState.running ⟨3, by omega⟩,
                  ⟨List.replicate k' Symbol.zero ++ Symbol.blank :: L,
                    Symbol.zero, Symbol.zero :: R⟩⟩ := by
            show step counterIncrement
                ⟨MachineState.running ⟨3, by omega⟩,
                  ⟨List.replicate (k' + 1) Symbol.zero ++ Symbol.blank :: L,
                    Symbol.zero, R⟩⟩ = _
            rw [hrep, step_counterIncrement_state3_nonblank
                  ⟨Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: L),
                    Symbol.zero, R⟩ hz]
            simp [Tape.moveLeft]
          rw [hstep]
          exact ih j L (Symbol.zero :: R) (by omega)

-- counterIncrement_running is proved in CounterPrependerSteps (imported there;
-- the private phase helpers below are the building blocks used by that proof).

/-- **`counterDecrement`**: the zero-form-preserving MIRROR of `counterIncrement`.
    Shrinks a blank-bounded `zero`-run by one cell — walking right to the right
    boundary `blank`, erasing the rightmost `zero` (`→ blank`), then walking back
    left and restoring the head to the leftmost counter cell. Unlike
    `resetDecrement` (which `flipZO`-resets the surviving units to `one`s, so a
    second pass over the now-`one`-form run does NOT decrement — it is not
    idempotent), `counterDecrement` keeps the counter in pure `zero`-form, making
    it the repeatable "consume one unit from the source slot" half of the
    `skipJPayloadCells` relocation shuttle (`13_remote_read_design.md §10i`). The
    state-2 leftward walk coincides with `counterIncrement`'s state 3. -/
def counterDecrement : TM 3 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      -- State 0 (walk right to the right boundary): on blank, step left into the
      -- counter to state 1; on a counter cell, preserve and move right.
      match r with
      | Symbol.blank => { nextState := MachineState.running ⟨1, by omega⟩
                          write := Symbol.blank
                          move  := Direction.left }
      | s => { nextState := MachineState.running ⟨0, by omega⟩
               write := s
               move  := Direction.right }
    else if q.val = 1 then
      -- State 1 (erase the rightmost zero): write blank, move left, go to 2.
      { nextState := MachineState.running ⟨2, by omega⟩
        write := Symbol.blank
        move  := Direction.left }
    else
      -- State 2 (walk left to the left boundary): on blank, halt+right (land on
      -- the leftmost counter cell); on a counter cell, preserve and move left.
      match r with
      | Symbol.blank => { nextState := MachineState.halted HaltState.accept
                          write := Symbol.blank
                          move  := Direction.right }
      | s => { nextState := MachineState.running ⟨2, by omega⟩
               write := s
               move  := Direction.left }

/-- counterDecrement state 0 on non-blank: preserve, move right, stay in state 0. -/
theorem step_counterDecrement_state0_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step counterDecrement
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := counterDecrement.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.right } : Config 3) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := counterDecrement.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.right } : Config 3) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := counterDecrement.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.right } : Config 3) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl

/-- counterDecrement state 0 on blank (right boundary): step left into the counter,
    go to state 1. -/
theorem step_counterDecrement_state0_blank (t : Tape) (h : t.head = Symbol.blank) :
    step counterDecrement
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := counterDecrement.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 3) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- counterDecrement state 1: erase (write blank), move left, go to state 2. -/
theorem step_counterDecrement_state1 (t : Tape) :
    step counterDecrement
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨2, by omega⟩
        tape := (t.write Symbol.blank).moveLeft } := by
  unfold step
  simp only
  show (let tr := counterDecrement.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rfl

/-- counterDecrement state 2 on non-blank: preserve, move left, stay in state 2. -/
theorem step_counterDecrement_state2_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step counterDecrement
        { state := MachineState.running ⟨2, by omega⟩, tape := t } =
      { state := MachineState.running ⟨2, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := counterDecrement.transition ⟨2, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨2, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 3) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := counterDecrement.transition ⟨2, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨2, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 3) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := counterDecrement.transition ⟨2, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨2, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.left } : Config 3) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl

/-- counterDecrement state 2 on blank (left boundary): halt-accept, move right
    (land on the leftmost counter cell). -/
theorem step_counterDecrement_state2_blank (t : Tape) (h : t.head = Symbol.blank) :
    step counterDecrement
        { state := MachineState.running ⟨2, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := counterDecrement.transition ⟨2, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 3) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- **Tape-tracking state-0 rightward walk for `counterDecrement`** over a
    `zero`-counter terminated on the *right* by a `blank` boundary. From state 0
    with the head on the leftmost of `m + 1` consecutive `zero`s (the `m` to the
    right bounded by a `blank`), after `m + 2` steps the machine is in state 1 with
    the head on the rightmost `zero`, the boundary `blank` pushed one cell right.
    Mirror of `counterIncrement_state0_walkToBlankRep` (the extra final left step
    is the state-0→state-1 transition's `Direction.left`). -/
theorem counterDecrement_state0_walkRight (m : Nat) (L R : List Symbol) :
    steps counterDecrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩
        (m + 2)
      = ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate m Symbol.zero ++ L, Symbol.zero, Symbol.blank :: R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  induction m generalizing L with
  | zero =>
      show step counterDecrement (step counterDecrement
              ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.zero, Symbol.blank :: R⟩⟩) = _
      rw [step_counterDecrement_state0_nonblank ⟨L, Symbol.zero, Symbol.blank :: R⟩ hz]
      have hm : (⟨L, Symbol.zero, Symbol.blank :: R⟩ : Tape).moveRight
              = ⟨Symbol.zero :: L, Symbol.blank, R⟩ := by simp [Tape.moveRight]
      rw [hm, step_counterDecrement_state0_blank ⟨Symbol.zero :: L, Symbol.blank, R⟩ rfl]
      have hm2 : (⟨Symbol.zero :: L, Symbol.blank, R⟩ : Tape).moveLeft
              = ⟨L, Symbol.zero, Symbol.blank :: R⟩ := by simp [Tape.moveLeft]
      rw [hm2]; simp
  | succ m ih =>
      rw [show m + 1 + 2 = 1 + (m + 2) from by omega, steps_add]
      have hrep : (List.replicate (m + 1) Symbol.zero ++ Symbol.blank :: R)
                = Symbol.zero :: (List.replicate m Symbol.zero ++ Symbol.blank :: R) := by
        rw [List.replicate_succ]; rfl
      have hstep : steps counterDecrement
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨L, Symbol.zero, List.replicate (m + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ 1
          = ⟨MachineState.running ⟨0, by omega⟩,
              ⟨Symbol.zero :: L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩ := by
        show step counterDecrement
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨L, Symbol.zero, List.replicate (m + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ = _
        rw [hrep, step_counterDecrement_state0_nonblank
              ⟨L, Symbol.zero, Symbol.zero :: (List.replicate m Symbol.zero ++ Symbol.blank :: R)⟩ hz]
        simp [Tape.moveRight]
      rw [hstep, ih (Symbol.zero :: L)]
      simp [List.replicate_succ', List.append_assoc]

/-- **Tape-tracking state-2 leftward walk for `counterDecrement`** — identical in
    behaviour to `counterIncrement_state3_walkToBlankRep` (state 2 = its state 3).
    From state 2 with the head on the rightmost of `k + 1` `zero`s (the `k` to the
    left bounded by a `blank`), after `k + 2` steps the machine halt-accepts with
    the head back on the leftmost counter cell. -/
theorem counterDecrement_state2_walkLeft (k : Nat) (L R : List Symbol) :
    steps counterDecrement
        ⟨MachineState.running ⟨2, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩
        (k + 2)
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.blank :: L, Symbol.zero, List.replicate k Symbol.zero ++ R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  induction k generalizing R with
  | zero =>
      show step counterDecrement (step counterDecrement
              ⟨MachineState.running ⟨2, by omega⟩, ⟨Symbol.blank :: L, Symbol.zero, R⟩⟩) = _
      rw [step_counterDecrement_state2_nonblank ⟨Symbol.blank :: L, Symbol.zero, R⟩ hz]
      have hm : (⟨Symbol.blank :: L, Symbol.zero, R⟩ : Tape).moveLeft
              = ⟨L, Symbol.blank, Symbol.zero :: R⟩ := by simp [Tape.moveLeft]
      rw [hm, step_counterDecrement_state2_blank ⟨L, Symbol.blank, Symbol.zero :: R⟩ rfl]
      have hm2 : (⟨L, Symbol.blank, Symbol.zero :: R⟩ : Tape).moveRight
              = ⟨Symbol.blank :: L, Symbol.zero, R⟩ := by simp [Tape.moveRight]
      rw [hm2]; simp
  | succ k ih =>
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      have hrep : (List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L)
                = Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.blank :: L) := by
        rw [List.replicate_succ]; rfl
      have hstep : steps counterDecrement
            ⟨MachineState.running ⟨2, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩ 1
          = ⟨MachineState.running ⟨2, by omega⟩,
              ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, Symbol.zero :: R⟩⟩ := by
        show step counterDecrement
            ⟨MachineState.running ⟨2, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩ = _
        rw [hrep, step_counterDecrement_state2_nonblank
              ⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.blank :: L), Symbol.zero, R⟩ hz]
        simp [Tape.moveLeft]
      rw [hstep, ih (Symbol.zero :: R)]
      simp [List.replicate_succ', List.append_assoc]

/-- **Packaged full run of `counterDecrement` over an interior counter slot —
    the exact inverse of `counterIncrement_run`.** Input: the head on the leftmost
    of a `zero`-counter of `k + 2` cells, bounded on the left by a `blank` and on
    the right by a `blank` (the right boundary) followed by `R`. After `2 * k + 6`
    steps the machine halt-accepts: the counter has shrunk by one cell (`k + 1`
    zeros), the erased cell is now `blank` (so an extra `blank` precedes the old
    boundary), and the head is back on the leftmost counter cell. This is the
    repeatable "consume one unit from the source slot" half of the
    `skipJPayloadCells` relocation shuttle (`13_remote_read_design.md §10i`). -/
theorem counterDecrement_run (k : Nat) (L R : List Symbol) :
    steps counterDecrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨Symbol.blank :: L, Symbol.zero,
            List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩
        (2 * k + 6)
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.blank :: L, Symbol.zero,
            List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank :: R⟩⟩ := by
  rw [show 2 * k + 6 = (k + 1 + 2) + (1 + (k + 2)) from by omega, steps_add,
      counterDecrement_state0_walkRight (k + 1) (Symbol.blank :: L) R, steps_add]
  have h1 : steps counterDecrement
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero, Symbol.blank :: R⟩⟩ 1
      = ⟨MachineState.running ⟨2, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero,
            Symbol.blank :: Symbol.blank :: R⟩⟩ := by
    show step counterDecrement
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero, Symbol.blank :: R⟩⟩ = _
    rw [step_counterDecrement_state1
          ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L, Symbol.zero, Symbol.blank :: R⟩]
    have hrep : List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: L
              = Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.blank :: L) := by
      rw [List.replicate_succ]; rfl
    rw [hrep]; simp [Tape.write, Tape.moveLeft]
  rw [h1, counterDecrement_state2_walkLeft k L (Symbol.blank :: Symbol.blank :: R)]

/-- **State-0 walk running invariant for `counterDecrement`:** every step
    i ≤ m + 1 during the rightward walk phase stays in state 0. Step m + 2
    is the terminal transition to state 1. -/
private theorem counterDecrement_state0_running_at :
    ∀ (m i : Nat) (L R : List Symbol), i ≤ m + 1 →
      (steps counterDecrement
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩
          i).state
        = MachineState.running ⟨0, by omega⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro m
  induction m with
  | zero =>
      intro i L R hle
      cases i with
      | zero => rfl
      | succ j =>
          have hj : j = 0 := by omega
          subst hj
          show (step counterDecrement
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨L, Symbol.zero, Symbol.blank :: R⟩⟩).state = _
          rw [step_counterDecrement_state0_nonblank ⟨L, Symbol.zero, Symbol.blank :: R⟩ hz]
  | succ m' ih =>
      intro i L R hle
      cases i with
      | zero => rfl
      | succ j =>
          rw [show j + 1 = 1 + j from by omega, steps_add]
          have hrep : List.replicate (m' + 1) Symbol.zero ++ Symbol.blank :: R
              = Symbol.zero :: (List.replicate m' Symbol.zero ++ Symbol.blank :: R) := by
            rw [List.replicate_succ]; rfl
          have hstep : steps counterDecrement
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨L, Symbol.zero,
                    List.replicate (m' + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ 1
              = ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨Symbol.zero :: L, Symbol.zero,
                    List.replicate m' Symbol.zero ++ Symbol.blank :: R⟩⟩ := by
            show step counterDecrement
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨L, Symbol.zero,
                    List.replicate (m' + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ = _
            rw [hrep, step_counterDecrement_state0_nonblank
                  ⟨L, Symbol.zero,
                    Symbol.zero :: (List.replicate m' Symbol.zero ++ Symbol.blank :: R)⟩ hz]
            simp [Tape.moveRight]
          rw [hstep]
          exact ih j (Symbol.zero :: L) R (by omega)

/-- **State-2 walk running invariant for `counterDecrement`:** every step
    i ≤ k + 1 during the leftward walk phase stays in state 2. Step k + 2
    is the terminal halt-accept. -/
private theorem counterDecrement_state2_running_at :
    ∀ (k i : Nat) (L R : List Symbol), i ≤ k + 1 →
      (steps counterDecrement
          ⟨MachineState.running ⟨2, by omega⟩,
            ⟨List.replicate k Symbol.zero ++ Symbol.blank :: L, Symbol.zero, R⟩⟩
          i).state
        = MachineState.running ⟨2, by omega⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  intro k
  induction k with
  | zero =>
      intro i L R hle
      cases i with
      | zero => rfl
      | succ j =>
          have hj : j = 0 := by omega
          subst hj
          show (step counterDecrement
              ⟨MachineState.running ⟨2, by omega⟩,
                ⟨Symbol.blank :: L, Symbol.zero, R⟩⟩).state = _
          rw [step_counterDecrement_state2_nonblank ⟨Symbol.blank :: L, Symbol.zero, R⟩ hz]
  | succ k' ih =>
      intro i L R hle
      cases i with
      | zero => rfl
      | succ j =>
          rw [show j + 1 = 1 + j from by omega, steps_add]
          have hrep : List.replicate (k' + 1) Symbol.zero ++ Symbol.blank :: L
              = Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: L) := by
            rw [List.replicate_succ]; rfl
          have hstep : steps counterDecrement
                ⟨MachineState.running ⟨2, by omega⟩,
                  ⟨List.replicate (k' + 1) Symbol.zero ++ Symbol.blank :: L,
                    Symbol.zero, R⟩⟩ 1
              = ⟨MachineState.running ⟨2, by omega⟩,
                  ⟨List.replicate k' Symbol.zero ++ Symbol.blank :: L,
                    Symbol.zero, Symbol.zero :: R⟩⟩ := by
            show step counterDecrement
                ⟨MachineState.running ⟨2, by omega⟩,
                  ⟨List.replicate (k' + 1) Symbol.zero ++ Symbol.blank :: L,
                    Symbol.zero, R⟩⟩ = _
            rw [hrep, step_counterDecrement_state2_nonblank
                  ⟨Symbol.zero :: (List.replicate k' Symbol.zero ++ Symbol.blank :: L),
                    Symbol.zero, R⟩ hz]
            simp [Tape.moveLeft]
          rw [hstep]
          exact ih j L (Symbol.zero :: R) (by omega)

-- counterDecrement_running is proved in CounterPrependerSteps (imported there).

-- ============================================================================
-- counterDecrementMark — MARK-anchored variant of counterDecrement (fix (B),
-- `13_remote_read_design.md §10i-ter`). Identical to `counterDecrement` except
-- the state-2 re-home walks left to a `mark` boundary (halt on `mark`) instead
-- of a `blank` boundary, so it composes with a left-`mark`-anchored source slot
-- whose drain leaves the head reading the gap blank (the loop exit symbol).
-- States 0 (walk right to the right-boundary blank) and 1 (erase rightmost) are
-- IDENTICAL to `counterDecrement`; only state 2's halt symbol changes.
-- ============================================================================

def counterDecrementMark : TM 3 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      match r with
      | Symbol.blank => { nextState := MachineState.running ⟨1, by omega⟩
                          write := Symbol.blank
                          move  := Direction.left }
      | s => { nextState := MachineState.running ⟨0, by omega⟩
               write := s
               move  := Direction.right }
    else if q.val = 1 then
      { nextState := MachineState.running ⟨2, by omega⟩
        write := Symbol.blank
        move  := Direction.left }
    else
      -- State 2 (walk left to the left MARK boundary): on mark, halt+right (land
      -- on the leftmost counter cell); on anything else, preserve and move left.
      match r with
      | Symbol.mark => { nextState := MachineState.halted HaltState.accept
                         write := Symbol.mark
                         move  := Direction.right }
      | s => { nextState := MachineState.running ⟨2, by omega⟩
               write := s
               move  := Direction.left }

/-- counterDecrementMark state 0 on non-blank: preserve, move right, stay in state 0. -/
theorem step_counterDecrementMark_state0_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step counterDecrementMark
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := counterDecrementMark.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.right } : Config 3) = _
      have h_write : t.write Symbol.zero = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := counterDecrementMark.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.right } : Config 3) = _
      have h_write : t.write Symbol.one = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := counterDecrementMark.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.right } : Config 3) = _
      have h_write : t.write Symbol.mark = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl

/-- counterDecrementMark state 0 on blank (right boundary): step left, go to state 1. -/
theorem step_counterDecrementMark_state0_blank (t : Tape) (h : t.head = Symbol.blank) :
    step counterDecrementMark
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := counterDecrementMark.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 3) = _
  have h_write : t.write Symbol.blank = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- counterDecrementMark state 1: erase (write blank), move left, go to state 2. -/
theorem step_counterDecrementMark_state1 (t : Tape) :
    step counterDecrementMark
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨2, by omega⟩
        tape := (t.write Symbol.blank).moveLeft } := by
  unfold step
  simp only
  show (let tr := counterDecrementMark.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rfl

/-- counterDecrementMark state 2 on non-mark: preserve, move left, stay in state 2. -/
theorem step_counterDecrementMark_state2_nonmark (t : Tape) (h : t.head ≠ Symbol.mark) :
    step counterDecrementMark
        { state := MachineState.running ⟨2, by omega⟩, tape := t } =
      { state := MachineState.running ⟨2, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | mark => exact absurd h_head h
  | blank =>
      show (let tr := counterDecrementMark.transition ⟨2, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.blank from h_head]
      show ({ state := MachineState.running ⟨2, by omega⟩
              tape := applyMove (t.write Symbol.blank) Direction.left } : Config 3) = _
      have h_write : t.write Symbol.blank = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | zero =>
      show (let tr := counterDecrementMark.transition ⟨2, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨2, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 3) = _
      have h_write : t.write Symbol.zero = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := counterDecrementMark.transition ⟨2, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨2, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 3) = _
      have h_write : t.write Symbol.one = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl

/-- counterDecrementMark state 2 on mark (left boundary): halt-accept, move right
    (land on the leftmost counter cell). -/
theorem step_counterDecrementMark_state2_mark (t : Tape) (h : t.head = Symbol.mark) :
    step counterDecrementMark
        { state := MachineState.running ⟨2, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := counterDecrementMark.transition ⟨2, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write Symbol.mark) Direction.right } : Config 3) = _
  have h_write : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- **State-0 rightward walk for `counterDecrementMark`** — identical behaviour to
    `counterDecrement_state0_walkRight` (states 0,1 are the same). -/
theorem counterDecrementMark_state0_walkRight (m : Nat) (L R : List Symbol) :
    steps counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩
        (m + 2)
      = ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate m Symbol.zero ++ L, Symbol.zero, Symbol.blank :: R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.blank := by decide
  induction m generalizing L with
  | zero =>
      show step counterDecrementMark (step counterDecrementMark
              ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.zero, Symbol.blank :: R⟩⟩) = _
      rw [step_counterDecrementMark_state0_nonblank ⟨L, Symbol.zero, Symbol.blank :: R⟩ hz]
      have hm : (⟨L, Symbol.zero, Symbol.blank :: R⟩ : Tape).moveRight
              = ⟨Symbol.zero :: L, Symbol.blank, R⟩ := by simp [Tape.moveRight]
      rw [hm, step_counterDecrementMark_state0_blank ⟨Symbol.zero :: L, Symbol.blank, R⟩ rfl]
      have hm2 : (⟨Symbol.zero :: L, Symbol.blank, R⟩ : Tape).moveLeft
              = ⟨L, Symbol.zero, Symbol.blank :: R⟩ := by simp [Tape.moveLeft]
      rw [hm2]; simp
  | succ m ih =>
      rw [show m + 1 + 2 = 1 + (m + 2) from by omega, steps_add]
      have hrep : (List.replicate (m + 1) Symbol.zero ++ Symbol.blank :: R)
                = Symbol.zero :: (List.replicate m Symbol.zero ++ Symbol.blank :: R) := by
        rw [List.replicate_succ]; rfl
      have hstep : steps counterDecrementMark
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨L, Symbol.zero, List.replicate (m + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ 1
          = ⟨MachineState.running ⟨0, by omega⟩,
              ⟨Symbol.zero :: L, Symbol.zero, List.replicate m Symbol.zero ++ Symbol.blank :: R⟩⟩ := by
        show step counterDecrementMark
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨L, Symbol.zero, List.replicate (m + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩ = _
        rw [hrep, step_counterDecrementMark_state0_nonblank
              ⟨L, Symbol.zero, Symbol.zero :: (List.replicate m Symbol.zero ++ Symbol.blank :: R)⟩ hz]
        simp [Tape.moveRight]
      rw [hstep, ih (Symbol.zero :: L)]
      simp [List.replicate_succ', List.append_assoc]

/-- **State-2 leftward walk for `counterDecrementMark`** to the left `mark`
    boundary. From state 2 with the head on the rightmost of `k + 1` `zero`s
    (the `k` to the left bounded by a `mark`), after `k + 2` steps the machine
    halt-accepts with the head back on the leftmost counter cell. -/
theorem counterDecrementMark_state2_walkLeft (k : Nat) (L R : List Symbol) :
    steps counterDecrementMark
        ⟨MachineState.running ⟨2, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.mark :: L, Symbol.zero, R⟩⟩
        (k + 2)
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.mark :: L, Symbol.zero, List.replicate k Symbol.zero ++ R⟩⟩ := by
  have hz : (Symbol.zero : Symbol) ≠ Symbol.mark := by decide
  induction k generalizing R with
  | zero =>
      show step counterDecrementMark (step counterDecrementMark
              ⟨MachineState.running ⟨2, by omega⟩, ⟨Symbol.mark :: L, Symbol.zero, R⟩⟩) = _
      rw [step_counterDecrementMark_state2_nonmark ⟨Symbol.mark :: L, Symbol.zero, R⟩ hz]
      have hm : (⟨Symbol.mark :: L, Symbol.zero, R⟩ : Tape).moveLeft
              = ⟨L, Symbol.mark, Symbol.zero :: R⟩ := by simp [Tape.moveLeft]
      rw [hm, step_counterDecrementMark_state2_mark ⟨L, Symbol.mark, Symbol.zero :: R⟩ rfl]
      have hm2 : (⟨L, Symbol.mark, Symbol.zero :: R⟩ : Tape).moveRight
              = ⟨Symbol.mark :: L, Symbol.zero, R⟩ := by simp [Tape.moveRight]
      rw [hm2]; simp
  | succ k ih =>
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      have hrep : (List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L)
                = Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.mark :: L) := by
        rw [List.replicate_succ]; rfl
      have hstep : steps counterDecrementMark
            ⟨MachineState.running ⟨2, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L, Symbol.zero, R⟩⟩ 1
          = ⟨MachineState.running ⟨2, by omega⟩,
              ⟨List.replicate k Symbol.zero ++ Symbol.mark :: L, Symbol.zero, Symbol.zero :: R⟩⟩ := by
        show step counterDecrementMark
            ⟨MachineState.running ⟨2, by omega⟩,
              ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L, Symbol.zero, R⟩⟩ = _
        rw [hrep, step_counterDecrementMark_state2_nonmark
              ⟨Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.mark :: L), Symbol.zero, R⟩ hz]
        simp [Tape.moveLeft]
      rw [hstep, ih (Symbol.zero :: R)]
      simp [List.replicate_succ', List.append_assoc]

/-- **Packaged full run of `counterDecrementMark`** — the MARK-anchored mirror of
    `counterDecrement_run`. Input: the head on the leftmost of a `zero`-counter of
    `k + 2` cells, bounded on the LEFT by a `mark` (the permanent anchor) and on the
    right by a `blank` followed by `R`. After `2 * k + 6` steps the machine
    halt-accepts: the counter shrank by one cell, the erased cell is now `blank`, and
    the head is back on the leftmost counter cell, the `mark` anchor preserved. -/
theorem counterDecrementMark_run (k : Nat) (L R : List Symbol) :
    steps counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨Symbol.mark :: L, Symbol.zero,
            List.replicate (k + 1) Symbol.zero ++ Symbol.blank :: R⟩⟩
        (2 * k + 6)
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.mark :: L, Symbol.zero,
            List.replicate k Symbol.zero ++ Symbol.blank :: Symbol.blank :: R⟩⟩ := by
  rw [show 2 * k + 6 = (k + 1 + 2) + (1 + (k + 2)) from by omega, steps_add,
      counterDecrementMark_state0_walkRight (k + 1) (Symbol.mark :: L) R, steps_add]
  have h1 : steps counterDecrementMark
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩ 1
      = ⟨MachineState.running ⟨2, by omega⟩,
          ⟨List.replicate k Symbol.zero ++ Symbol.mark :: L, Symbol.zero,
            Symbol.blank :: Symbol.blank :: R⟩⟩ := by
    show step counterDecrementMark
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩ = _
    rw [step_counterDecrementMark_state1
          ⟨List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩]
    have hrep : List.replicate (k + 1) Symbol.zero ++ Symbol.mark :: L
              = Symbol.zero :: (List.replicate k Symbol.zero ++ Symbol.mark :: L) := by
      rw [List.replicate_succ]; rfl
    rw [hrep]; simp [Tape.write, Tape.moveLeft]
  rw [h1, counterDecrementMark_state2_walkLeft k L (Symbol.blank :: Symbol.blank :: R)]

/-- **`counterDecrementMark` on the LONE unit** (`13_remote_read_design.md §10i-quater`).
    When the source slot holds a single unit — the head `zero` sits directly against
    the gap `blank`, with the permanent left `mark` adjacent — `counterDecrementMark`
    ERASES that last unit and re-homes the head onto the cell right of the mark, which
    is now the gap `blank`. This is the loop's FINAL iteration: it is what makes the
    head read `blank` so `loop_with_exit … Symbol.blank` can exit. (The `…_run` lemma
    above is stated only for `replicate (k+1)`, `k ≥ 0`, i.e. A ≥ 2; this is the A = 1
    boundary the same machine also handles.) Runs in exactly 4 steps:
    `0→0` (skip the lone zero), `0→1` (hit the gap blank, step back), `1→2` (erase),
    `2→accept` (re-home to the mark, step right). -/
theorem counterDecrementMark_run_lone (L R : List Symbol) :
    steps counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩
        4
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.mark :: L, Symbol.blank, Symbol.blank :: R⟩⟩ := by
  have h0 : step counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩
      = ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.zero :: Symbol.mark :: L, Symbol.blank, R⟩⟩ := by
    rw [step_counterDecrementMark_state0_nonblank
      (⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩ : Tape)
      (show (Symbol.zero : Symbol) ≠ Symbol.blank by decide)]; rfl
  have h1 : step counterDecrementMark
        ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.zero :: Symbol.mark :: L, Symbol.blank, R⟩⟩
      = ⟨MachineState.running ⟨1, by omega⟩, ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩ := by
    rw [step_counterDecrementMark_state0_blank
      (⟨Symbol.zero :: Symbol.mark :: L, Symbol.blank, R⟩ : Tape)
      (rfl : (Symbol.blank : Symbol) = Symbol.blank)]; rfl
  have h2 : step counterDecrementMark
        ⟨MachineState.running ⟨1, by omega⟩, ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩
      = ⟨MachineState.running ⟨2, by omega⟩, ⟨L, Symbol.mark, Symbol.blank :: Symbol.blank :: R⟩⟩ := by
    rw [step_counterDecrementMark_state1]; rfl
  have h3 : step counterDecrementMark
        ⟨MachineState.running ⟨2, by omega⟩, ⟨L, Symbol.mark, Symbol.blank :: Symbol.blank :: R⟩⟩
      = ⟨MachineState.halted HaltState.accept, ⟨Symbol.mark :: L, Symbol.blank, Symbol.blank :: R⟩⟩ := by
    rw [step_counterDecrementMark_state2_mark
      (⟨L, Symbol.mark, Symbol.blank :: Symbol.blank :: R⟩ : Tape)
      (rfl : (Symbol.mark : Symbol) = Symbol.mark)]; rfl
  show step counterDecrementMark (step counterDecrementMark (step counterDecrementMark
        (step counterDecrementMark
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨Symbol.mark :: L, Symbol.zero, Symbol.blank :: R⟩⟩))) = _
  rw [h0, h1, h2, h3]

-- ============================================================================
-- Section 13: moveRightFixedTimes gadget — walk right N times (N fixed)
-- ============================================================================

/-- **`moveRightFixedTimes n`**: an `(n+1)`-state TM that on any
    input walks right exactly `n` times (preserving symbols) and
    then halt-accepts.

    Step count: `n + 1` (one step per state). Total tape effect: head
    advances `n` positions to the right; no symbol modifications.

    Used by the counter-prepender's Phase 0.5 to walk back from the
    leftmost prepended zero to position `0` (the start of input). -/
def moveRightFixedTimes (n : Nat) : TM (n + 1) where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if h_final : q.val = n then
      { nextState := MachineState.halted HaltState.accept
        write := r
        move  := Direction.stay }
    else
      have h_lt : q.val + 1 < n + 1 := by
        have h := q.isLt
        omega
      { nextState := MachineState.running ⟨q.val + 1, h_lt⟩
        write := r
        move  := Direction.right }

/-- moveRightFixedTimes single-step at state i < n: preserve, move right,
    go to state i+1. -/
theorem step_moveRightFixedTimes_advance (n i : Nat) (h_lt : i < n) (t : Tape) :
    step (moveRightFixedTimes n)
        { state := MachineState.running ⟨i, by omega⟩, tape := t } =
      { state := MachineState.running ⟨i + 1, by omega⟩
        tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := (moveRightFixedTimes n).transition ⟨i, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (n + 1))) = _
  have h_ne : i ≠ n := Nat.ne_of_lt h_lt
  show (let tr : Transition (n + 1) :=
          (if _ : i = n then
              { nextState := MachineState.halted HaltState.accept
                write := t.read
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨i + 1, by omega⟩
                write := t.read
                move := Direction.right })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (n + 1))) = _
  rw [dif_neg h_ne]
  show ({ state := MachineState.running ⟨i + 1, by omega⟩
          tape := applyMove (t.write t.read) Direction.right } : Config (n + 1)) = _
  have h_write : t.write t.read = t := Tape.write_read t
  rw [h_write]; rfl

/-- moveRightFixedTimes single-step at state n (final): preserve, stay,
    halt-accept. -/
theorem step_moveRightFixedTimes_halt (n : Nat) (t : Tape) :
    step (moveRightFixedTimes n)
        { state := MachineState.running ⟨n, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  show (let tr := (moveRightFixedTimes n).transition ⟨n, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (n + 1))) = _
  show (let tr : Transition (n + 1) :=
          (if _ : n = n then
              { nextState := MachineState.halted HaltState.accept
                write := t.read
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨n + 1, by omega⟩
                write := t.read
                move := Direction.right })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (n + 1))) = _
  rw [dif_pos rfl]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write t.read) Direction.stay } : Config (n + 1)) = _
  show ({ state := MachineState.halted HaltState.accept
          tape := t.write t.read } : Config (n + 1)) = _
  rw [Tape.write_read]

/-- **Multi-step accept for moveRightFixedTimes (parameterized by
    remaining steps).** If from state `i` we have exactly `r + 1`
    remaining steps to halt (so `r = n - i`), then after `r + 1`
    steps the TM halt-accepts.

    This is phrased on `r` (the remaining step count) rather than on
    `n - i` to make induction clean. -/
theorem moveRightFixedTimes_accepts_remaining (n : Nat) :
    ∀ (r : Nat) (i : Nat) (h_eq : i + r = n) (t : Tape),
      (steps (moveRightFixedTimes n)
          { state := MachineState.running ⟨i, by omega⟩, tape := t }
          (r + 1)).state = MachineState.halted HaltState.accept := by
  intro r
  induction r with
  | zero =>
      intro i h_eq t
      -- i = n from h_eq.
      have h_i : i = n := by omega
      -- We can't use subst (variable order issues); use congr / direct argument.
      have h_state_eq :
          (⟨MachineState.running ⟨i, by omega⟩, t⟩ : Config (n+1)) =
          (⟨MachineState.running ⟨n, by omega⟩, t⟩ : Config (n+1)) := by
        congr 1
        congr 1
        apply Fin.ext
        exact h_i
      show (steps (moveRightFixedTimes n)
              { state := MachineState.running ⟨i, by omega⟩, tape := t } 1).state =
            MachineState.halted HaltState.accept
      rw [h_state_eq]
      show (step (moveRightFixedTimes n)
              { state := MachineState.running ⟨n, by omega⟩, tape := t }).state =
            MachineState.halted HaltState.accept
      rw [step_moveRightFixedTimes_halt n t]
  | succ k ih =>
      intro i h_eq t
      have h_lt : i < n := by omega
      have h_step1 := step_moveRightFixedTimes_advance n i h_lt t
      have h_eq_next : (i + 1) + k = n := by omega
      have h_ih := ih (i + 1) h_eq_next t.moveRight
      -- k+1+1 = 1 + (k+1)
      show (steps (moveRightFixedTimes n)
              { state := MachineState.running ⟨i, by omega⟩, tape := t }
              (k + 1 + 1)).state = MachineState.halted HaltState.accept
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, steps_add]
      show (steps (moveRightFixedTimes n)
              (step (moveRightFixedTimes n)
                ⟨MachineState.running ⟨i, by omega⟩, t⟩)
              (k + 1)).state = _
      rw [h_step1]
      exact h_ih

/-- **Initial-config form:** `moveRightFixedTimes n` halts on every
    input in `n + 1` steps. -/
theorem moveRightFixedTimes_accepts (n : Nat) (x : BitString) :
    (steps (moveRightFixedTimes n) (initConfig (moveRightFixedTimes n) x)
        (n + 1)).state = MachineState.halted HaltState.accept := by
  show (steps (moveRightFixedTimes n)
          { state := MachineState.running ⟨0, by omega⟩, tape := initTape x }
          (n + 1)).state = MachineState.halted HaltState.accept
  exact moveRightFixedTimes_accepts_remaining n n 0 (by omega) (initTape x)

/-- **Iterate `Tape.moveRight` `n` times** (Mathlib-free local helper; the
    codebase does not import `Function.iterate`). -/
def tapeMoveRightN : Nat → Tape → Tape
  | 0,     t => t
  | n + 1, t => tapeMoveRightN n t.moveRight

/-- **Iterate `Tape.moveLeft` `n` times** (Mathlib-free local helper). -/
def tapeMoveLeftN : Nat → Tape → Tape
  | 0,     t => t
  | n + 1, t => tapeMoveLeftN n t.moveLeft

/-- **Tape post-condition for `moveRightFixedTimes` (remaining-steps form).**
    From state `i` with `r = n - i` moves remaining, after `r + 1` steps the tape
    is `Tape.moveRight` iterated `r` times on the input. Phrased on the remaining
    count `r` for clean induction (mirror of `moveRightFixedTimes_accepts_remaining`). -/
theorem moveRightFixedTimes_tape_remaining (n : Nat) :
    ∀ (r i : Nat) (_ : i + r = n) (t : Tape),
      (steps (moveRightFixedTimes n)
          ⟨MachineState.running ⟨i, by omega⟩, t⟩ (r + 1)).tape
        = tapeMoveRightN r t := by
  intro r
  induction r with
  | zero =>
      intro i h_eq t
      have h_i : i = n := by omega
      have h_state_eq : (⟨MachineState.running ⟨i, by omega⟩, t⟩ : Config (n + 1))
            = ⟨MachineState.running ⟨n, by omega⟩, t⟩ := by
        congr 1; congr 1; apply Fin.ext; exact h_i
      show (steps (moveRightFixedTimes n)
              ⟨MachineState.running ⟨i, by omega⟩, t⟩ 1).tape = _
      rw [h_state_eq]
      show (step (moveRightFixedTimes n)
              ⟨MachineState.running ⟨n, by omega⟩, t⟩).tape = _
      rw [step_moveRightFixedTimes_halt n t]; rfl
  | succ k ih =>
      intro i h_eq t
      have h_lt : i < n := by omega
      show (steps (moveRightFixedTimes n)
              ⟨MachineState.running ⟨i, by omega⟩, t⟩ (k + 1 + 1)).tape = _
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, steps_add]
      show (steps (moveRightFixedTimes n)
              (step (moveRightFixedTimes n)
                ⟨MachineState.running ⟨i, by omega⟩, t⟩) (k + 1)).tape = _
      rw [step_moveRightFixedTimes_advance n i h_lt t, ih (i + 1) (by omega) t.moveRight]
      rfl

/-- **Tape post-condition for `moveRightFixedTimes n`** (initial state form):
    after `n + 1` steps the head has advanced `n` cells right, the tape being
    `Tape.moveRight` iterated `n` times. The reusable tape companion of
    `moveRightFixedTimes_accepts`, needed by fixed-distance navigation (e.g. the
    `skipJPayloadCells` relocation shuttle, `13_remote_read_design.md §10i`). -/
theorem moveRightFixedTimes_tape (n : Nat) (t : Tape) :
    (steps (moveRightFixedTimes n)
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ (n + 1)).tape
      = tapeMoveRightN n t :=
  moveRightFixedTimes_tape_remaining n n 0 (by omega) t

/-- `tapeMoveRightN` peels its last application: `(k+1)`-fold = `k`-fold then one. -/
theorem tapeMoveRightN_succ_right (k : Nat) (t : Tape) :
    tapeMoveRightN (k + 1) t = (tapeMoveRightN k t).moveRight := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => show tapeMoveRightN (k + 1) t.moveRight = _; rw [ih t.moveRight]; rfl

/-- **Full config after `i ≤ n` steps of `moveRightFixedTimes n`:** running at
    state `i`, tape advanced `i` cells right. Supplies the running-throughout
    witness for the `RunBounded` leaf. -/
theorem moveRightFixedTimes_config_at (n : Nat) :
    ∀ (i : Nat) (_ : i ≤ n) (t : Tape),
      steps (moveRightFixedTimes n) ⟨MachineState.running ⟨0, by omega⟩, t⟩ i
        = ⟨MachineState.running ⟨i, by omega⟩, tapeMoveRightN i t⟩ := by
  intro i
  induction i with
  | zero => intro _ t; rfl
  | succ k ih =>
      intro hk t
      rw [steps_succ, ih (by omega) t,
          step_moveRightFixedTimes_advance n k (by omega) (tapeMoveRightN k t),
          ← tapeMoveRightN_succ_right k t]

-- ============================================================================
-- Section 14: walkLeftBlanksThenZeros gadget
-- ============================================================================

/-- **`walkLeftBlanksThenZeros`**: a 2-state TM that walks left
    through a region of blanks (state A = state 0), then through a
    region of zeros/ones (state B = state 1), halting at the second
    blank.

    Specifically:
    - State 0 (in blank region): on blank, move left, stay 0.
      On zero/one, move left, go to state 1.
    - State 1 (in non-blank region): on zero/one, move left, stay 1.
      On blank, halt-accept, move right (to be at the leftmost
      non-blank).

    **Pre-condition:** the tape's leftward trajectory from the
    starting head position passes through some `B ≥ 0` blanks, then
    `Z ≥ 1` zero/one symbols, then a blank.

    **Step count:** `B + Z + 2` (B steps in state 0, transition into
    state 1, then Z-1 steps in state 1 over remaining zeros, then 1
    final blank halting). Actually more carefully:
    - State 0: B steps over blanks (each is "read blank, move
      left"), then 1 step transitioning at the first zero (state 0
      reads zero, moves left, goes to state 1). Total state 0:
      `B + 1` steps.
    - State 1: Z-1 steps over remaining zeros, then 1 step at the
      ending blank (halt). Total state 1: `Z` steps.
    - Total: `B + Z + 1` steps. -/
def walkLeftBlanksThenZeros : TM 2 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      -- State 0 (in blanks region).
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨0, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | s =>
          -- Non-blank: this is the first non-blank, transition to state 1.
          { nextState := MachineState.running ⟨1, by omega⟩
            write := s
            move  := Direction.left }
    else
      -- State 1 (in zeros/ones region).
      match r with
      | Symbol.blank =>
          -- Reached the second blank (past the non-blank region). Halt.
          { nextState := MachineState.halted HaltState.accept
            write := Symbol.blank
            move  := Direction.right }
      | s =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := s
            move  := Direction.left }

/-- State 0 on blank: preserve, move left, stay 0. -/
theorem step_walkLeftBlanksThenZeros_state0_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftBlanksThenZeros
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftBlanksThenZeros.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 2) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- State 0 on non-blank: preserve, move left, go to state 1. -/
theorem step_walkLeftBlanksThenZeros_state0_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkLeftBlanksThenZeros
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftBlanksThenZeros.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 2) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftBlanksThenZeros.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 2) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftBlanksThenZeros.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.left } : Config 2) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- State 1 on non-blank: preserve, move left, stay 1. -/
theorem step_walkLeftBlanksThenZeros_state1_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkLeftBlanksThenZeros
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftBlanksThenZeros.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 2) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftBlanksThenZeros.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 2) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftBlanksThenZeros.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.left } : Config 2) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- State 1 on blank: halt-accept, move right. -/
theorem step_walkLeftBlanksThenZeros_state1_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftBlanksThenZeros
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := walkLeftBlanksThenZeros.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 2) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- **State-0 phase multi-step for walkLeftBlanksThenZeros.** From
    state 0 with head blank and left side consisting of `B` blanks
    followed by a non-blank then more symbols, after `B + 2` steps
    the TM is in state 1.

    Proof by induction on B (number of leading blanks). -/
theorem walkLeftBlanksThenZeros_state0_reaches_state1
    {right : List Symbol} {firstNonblank : Symbol}
    (B : Nat) (leftRest : List Symbol)
    (h_firstNonblank : firstNonblank ≠ Symbol.blank) :
    (steps walkLeftBlanksThenZeros
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate B Symbol.blank ++ [firstNonblank] ++ leftRest,
            Symbol.blank, right⟩⟩
        (B + 2)).state = MachineState.running ⟨1, by omega⟩ := by
  induction B generalizing right with
  | zero =>
      show (step walkLeftBlanksThenZeros
              (step walkLeftBlanksThenZeros
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨[] ++ [firstNonblank] ++ leftRest, Symbol.blank, right⟩⟩)).state =
            MachineState.running ⟨1, by omega⟩
      show (step walkLeftBlanksThenZeros
              (step walkLeftBlanksThenZeros
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨firstNonblank :: leftRest, Symbol.blank, right⟩⟩)).state =
            MachineState.running ⟨1, by omega⟩
      have h_step1 :=
        step_walkLeftBlanksThenZeros_state0_blank
          ⟨firstNonblank :: leftRest, Symbol.blank, right⟩ rfl
      rw [h_step1]
      have h_moveLeft :
          (⟨firstNonblank :: leftRest, Symbol.blank, right⟩ : Tape).moveLeft =
            ⟨leftRest, firstNonblank, Symbol.blank :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact congrArg Config.state
        (step_walkLeftBlanksThenZeros_state0_nonblank
          ⟨leftRest, firstNonblank, Symbol.blank :: right⟩ h_firstNonblank)
  | succ k ih =>
      show (steps walkLeftBlanksThenZeros
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨List.replicate (k + 1) Symbol.blank ++ [firstNonblank] ++ leftRest,
                 Symbol.blank, right⟩⟩
              (k + 1 + 2)).state = _
      have h_replicate :
          List.replicate (k + 1) Symbol.blank =
            Symbol.blank :: List.replicate k Symbol.blank := by
        simp [List.replicate]
      rw [h_replicate]
      show (steps walkLeftBlanksThenZeros
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨Symbol.blank :: (List.replicate k Symbol.blank ++
                                 [firstNonblank] ++ leftRest),
                 Symbol.blank, right⟩⟩
              (k + 1 + 2)).state = _
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      -- Convert `steps _ _ 1` to `step _ _` to enable h_step1 rewrite.
      change (steps walkLeftBlanksThenZeros
              (step walkLeftBlanksThenZeros
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨Symbol.blank :: (List.replicate k Symbol.blank ++
                                   [firstNonblank] ++ leftRest),
                   Symbol.blank, right⟩⟩)
              (k + 2)).state = _
      have h_step1 :=
        step_walkLeftBlanksThenZeros_state0_blank
          ⟨Symbol.blank :: (List.replicate k Symbol.blank ++
                            [firstNonblank] ++ leftRest),
            Symbol.blank, right⟩ rfl
      rw [h_step1]
      have h_moveLeft :
          (⟨Symbol.blank :: (List.replicate k Symbol.blank ++
                             [firstNonblank] ++ leftRest),
              Symbol.blank, right⟩ : Tape).moveLeft =
            ⟨List.replicate k Symbol.blank ++ [firstNonblank] ++ leftRest,
              Symbol.blank, Symbol.blank :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact ih (right := Symbol.blank :: right)

-- ============================================================================
-- Section 15: walkRightZerosThenBlanks gadget (mirror, with non-blank halt)
-- ============================================================================

/-- **`walkRightZerosThenBlanks`**: a 2-state TM that walks right
    through a region of zeros/ones (state 0), then through a region
    of blanks (state 1), halting at the first non-blank symbol
    after the blank region (head stays on it).

    Pattern: zeros... blanks... non-blank ← halt here.

    Used by the counter-prepender to walk from the new leftmost
    prepended zero back to the next input symbol `x[i+1]`. The
    rightward path passes through the prepended zeros, then the
    consumed blanks (from previous iterations), then x[i+1].

    State 0: in zero/one region.
      - zero/one: move right, stay 0.
      - blank: transition to state 1, no move. (At the first blank.)
    State 1: in blank region.
      - blank: move right, stay 1.
      - zero/one: halt-accept, no move. (At first non-blank past
        the blanks.) -/
def walkRightZerosThenBlanks : TM 2 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := Symbol.blank
            move  := Direction.stay }
      | s =>
          { nextState := MachineState.running ⟨0, by omega⟩
            write := s
            move  := Direction.right }
    else
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := Symbol.blank
            move  := Direction.right }
      | s =>
          { nextState := MachineState.halted HaltState.accept
            write := s
            move  := Direction.stay }

/-- State 0 on non-blank: preserve, move right, stay 0. -/
theorem step_walkRightZerosThenBlanks_state0_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkRightZerosThenBlanks
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkRightZerosThenBlanks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.right } : Config 2) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkRightZerosThenBlanks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.right } : Config 2) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkRightZerosThenBlanks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.right } : Config 2) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- State 0 on blank: transition to state 1, no move. -/
theorem step_walkRightZerosThenBlanks_state0_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkRightZerosThenBlanks
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t } := by
  unfold step
  simp only
  show (let tr := walkRightZerosThenBlanks.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.stay } : Config 2) = _
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := t.write Symbol.blank } : Config 2) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]

/-- State 1 on blank: preserve, move right, stay 1. -/
theorem step_walkRightZerosThenBlanks_state1_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkRightZerosThenBlanks
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := walkRightZerosThenBlanks.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 2) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- State 1 on non-blank: halt-accept, no move. -/
theorem step_walkRightZerosThenBlanks_state1_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkRightZerosThenBlanks
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkRightZerosThenBlanks.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.zero) Direction.stay } : Config 2) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkRightZerosThenBlanks.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.one) Direction.stay } : Config 2) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkRightZerosThenBlanks.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 2) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- **State-0 phase multi-step for walkRightZerosThenBlanks.** From
    state 0 with head non-blank and right side consisting of non-blank
    symbols, after `right.length + 2` steps the TM is in state 1
    (transitioned at the first blank past the non-blanks).

    Mirrors `walkRightToBlank_acceptsAt`'s induction structure. -/
theorem walkRightZerosThenBlanks_state0_reaches_state1
    {left : List Symbol} {head : Symbol}
    (right : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_right_nonblank : ∀ s ∈ right, s ≠ Symbol.blank) :
    (steps walkRightZerosThenBlanks
        ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
        (right.length + 2)).state = MachineState.running ⟨1, by omega⟩ := by
  induction right generalizing left head with
  | nil =>
      -- right = []. Step 1: non-blank head, move right, stay 0. New head = blank.
      -- Step 2: at blank, transition to state 1.
      show (step walkRightZerosThenBlanks
              (step walkRightZerosThenBlanks
                ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, []⟩⟩)).state =
            MachineState.running ⟨1, by omega⟩
      have h_step1 :=
        step_walkRightZerosThenBlanks_state0_nonblank ⟨left, head, []⟩ h_head_nonblank
      rw [h_step1]
      have h_moveRight :
          (⟨left, head, []⟩ : Tape).moveRight =
            ⟨head :: left, Symbol.blank, []⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight]
      exact congrArg Config.state
        (step_walkRightZerosThenBlanks_state0_blank
          ⟨head :: left, Symbol.blank, []⟩ rfl)
  | cons r rest ih =>
      have h_r_nonblank : r ≠ Symbol.blank :=
        h_right_nonblank r (by simp)
      have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
        fun s hs => h_right_nonblank s (by simp [hs])
      have h_step1 :=
        step_walkRightZerosThenBlanks_state0_nonblank ⟨left, head, r :: rest⟩ h_head_nonblank
      have h_moveRight :
          (⟨left, head, r :: rest⟩ : Tape).moveRight =
            ⟨head :: left, r, rest⟩ := by
        simp [Tape.moveRight]
      show (steps walkRightZerosThenBlanks
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, r :: rest⟩⟩
              (rest.length + 1 + 2)).state = _
      rw [show rest.length + 1 + 2 = 1 + (rest.length + 2) from by omega,
          steps_add]
      show (steps walkRightZerosThenBlanks
              (step walkRightZerosThenBlanks
                ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, r :: rest⟩⟩)
              (rest.length + 2)).state = _
      rw [h_step1, h_moveRight]
      exact ih (left := head :: left) (head := r) h_r_nonblank h_rest_nonblank

/-- **State-1 phase multi-step for walkRightZerosThenBlanks.** From
    state 1 with head blank and right side consisting of `B` blanks
    followed by a non-blank, after `B + 2` steps the TM halt-accepts. -/
theorem walkRightZerosThenBlanks_state1_halts_through_blanks
    {left : List Symbol} {firstNonblank : Symbol}
    (blanks : Nat) (rest : List Symbol)
    (h_firstNonblank : firstNonblank ≠ Symbol.blank) :
    (steps walkRightZerosThenBlanks
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨left, Symbol.blank,
            List.replicate blanks Symbol.blank ++ [firstNonblank] ++ rest⟩⟩
        (blanks + 2)).state = MachineState.halted HaltState.accept := by
  induction blanks generalizing left with
  | zero =>
      -- blanks = 0: right starts with firstNonblank.
      show (step walkRightZerosThenBlanks
              (step walkRightZerosThenBlanks
                ⟨MachineState.running ⟨1, by omega⟩,
                 ⟨left, Symbol.blank, [] ++ [firstNonblank] ++ rest⟩⟩)).state =
            MachineState.halted HaltState.accept
      show (step walkRightZerosThenBlanks
              (step walkRightZerosThenBlanks
                ⟨MachineState.running ⟨1, by omega⟩,
                 ⟨left, Symbol.blank, firstNonblank :: rest⟩⟩)).state =
            MachineState.halted HaltState.accept
      have h_step1 :=
        step_walkRightZerosThenBlanks_state1_blank
          ⟨left, Symbol.blank, firstNonblank :: rest⟩ rfl
      rw [h_step1]
      have h_moveRight :
          (⟨left, Symbol.blank, firstNonblank :: rest⟩ : Tape).moveRight =
            ⟨Symbol.blank :: left, firstNonblank, rest⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight]
      exact congrArg Config.state
        (step_walkRightZerosThenBlanks_state1_nonblank
          ⟨Symbol.blank :: left, firstNonblank, rest⟩ h_firstNonblank)
  | succ k ih =>
      -- blanks = k+1: walk through one blank, recurse.
      show (steps walkRightZerosThenBlanks
              ⟨MachineState.running ⟨1, by omega⟩,
               ⟨left, Symbol.blank,
                 List.replicate (k + 1) Symbol.blank ++ [firstNonblank] ++ rest⟩⟩
              (k + 1 + 2)).state = _
      have h_replicate :
          List.replicate (k + 1) Symbol.blank =
            Symbol.blank :: List.replicate k Symbol.blank := by
        simp [List.replicate]
      rw [h_replicate]
      show (steps walkRightZerosThenBlanks
              ⟨MachineState.running ⟨1, by omega⟩,
               ⟨left, Symbol.blank,
                 Symbol.blank :: (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩⟩
              (k + 1 + 2)).state = _
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      show (steps walkRightZerosThenBlanks
              (steps walkRightZerosThenBlanks
                ⟨MachineState.running ⟨1, by omega⟩,
                 ⟨left, Symbol.blank,
                   Symbol.blank ::
                     (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩⟩ 1)
              (k + 2)).state = _
      show (steps walkRightZerosThenBlanks
              (step walkRightZerosThenBlanks
                ⟨MachineState.running ⟨1, by omega⟩,
                 ⟨left, Symbol.blank,
                   Symbol.blank ::
                     (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩⟩)
              (k + 2)).state = _
      have h_step1 :=
        step_walkRightZerosThenBlanks_state1_blank
          ⟨left, Symbol.blank,
            Symbol.blank :: (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩
          rfl
      rw [h_step1]
      have h_moveRight :
          (⟨left, Symbol.blank,
              Symbol.blank ::
                (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩ : Tape).moveRight =
            ⟨Symbol.blank :: left, Symbol.blank,
              List.replicate k Symbol.blank ++ [firstNonblank] ++ rest⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight]
      exact ih (left := Symbol.blank :: left)

-- ============================================================================
-- Section 15b: walkLeftZerosThenBlanks gadget
-- ============================================================================

/-- **`walkLeftZerosThenBlanks`**: a 2-state TM that walks left
    through a region of zeros/ones (state 0), then through a region
    of blanks (state 1), halting at the first non-blank past the
    blank region.

    Mirror of `walkRightZerosThenBlanks` for the left direction.
    Used by counter-prepender's Phase A walk-back step. -/
def walkLeftZerosThenBlanks : TM 2 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := Symbol.blank
            move  := Direction.stay }
      | s =>
          { nextState := MachineState.running ⟨0, by omega⟩
            write := s
            move  := Direction.left }
    else
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | s =>
          { nextState := MachineState.halted HaltState.accept
            write := s
            move  := Direction.stay }

/-- State 0 on non-blank: preserve, move left, stay 0. -/
theorem step_walkLeftZerosThenBlanks_state0_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkLeftZerosThenBlanks
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftZerosThenBlanks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 2) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftZerosThenBlanks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 2) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftZerosThenBlanks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.left } : Config 2) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- State 0 on blank: transition to state 1, no move. -/
theorem step_walkLeftZerosThenBlanks_state0_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftZerosThenBlanks
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t } := by
  unfold step
  simp only
  show (let tr := walkLeftZerosThenBlanks.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.stay } : Config 2) = _
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := t.write Symbol.blank } : Config 2) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]

/-- State 1 on blank: preserve, move left, stay 1. -/
theorem step_walkLeftZerosThenBlanks_state1_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftZerosThenBlanks
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftZerosThenBlanks.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 2) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- State 1 on non-blank: halt-accept, no move. -/
theorem step_walkLeftZerosThenBlanks_state1_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkLeftZerosThenBlanks
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftZerosThenBlanks.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.zero) Direction.stay } : Config 2) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftZerosThenBlanks.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.one) Direction.stay } : Config 2) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftZerosThenBlanks.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 2) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- **State-0 phase multi-step for walkLeftZerosThenBlanks.** From
    state 0 with head non-blank and left side consisting of non-blank
    symbols, after `left.length + 2` steps the TM is in state 1. -/
theorem walkLeftZerosThenBlanks_state0_reaches_state1
    {right : List Symbol} {head : Symbol}
    (left : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_left_nonblank : ∀ s ∈ left, s ≠ Symbol.blank) :
    (steps walkLeftZerosThenBlanks
        ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, right⟩⟩
        (left.length + 2)).state = MachineState.running ⟨1, by omega⟩ := by
  induction left generalizing right head with
  | nil =>
      show (step walkLeftZerosThenBlanks
              (step walkLeftZerosThenBlanks
                ⟨MachineState.running ⟨0, by omega⟩, ⟨[], head, right⟩⟩)).state =
            MachineState.running ⟨1, by omega⟩
      have h_step1 :=
        step_walkLeftZerosThenBlanks_state0_nonblank ⟨[], head, right⟩ h_head_nonblank
      rw [h_step1]
      have h_moveLeft :
          (⟨[], head, right⟩ : Tape).moveLeft =
            ⟨[], Symbol.blank, head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact congrArg Config.state
        (step_walkLeftZerosThenBlanks_state0_blank
          ⟨[], Symbol.blank, head :: right⟩ rfl)
  | cons l rest ih =>
      have h_l_nonblank : l ≠ Symbol.blank :=
        h_left_nonblank l (by simp)
      have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
        fun s hs => h_left_nonblank s (by simp [hs])
      have h_step1 :=
        step_walkLeftZerosThenBlanks_state0_nonblank ⟨l :: rest, head, right⟩ h_head_nonblank
      have h_moveLeft :
          (⟨l :: rest, head, right⟩ : Tape).moveLeft =
            ⟨rest, l, head :: right⟩ := by
        simp [Tape.moveLeft]
      show (steps walkLeftZerosThenBlanks
              ⟨MachineState.running ⟨0, by omega⟩, ⟨l :: rest, head, right⟩⟩
              (rest.length + 1 + 2)).state = _
      rw [show rest.length + 1 + 2 = 1 + (rest.length + 2) from by omega,
          steps_add]
      change (steps walkLeftZerosThenBlanks
              (step walkLeftZerosThenBlanks
                ⟨MachineState.running ⟨0, by omega⟩, ⟨l :: rest, head, right⟩⟩)
              (rest.length + 2)).state = _
      rw [h_step1, h_moveLeft]
      exact ih (right := head :: right) (head := l) h_l_nonblank h_rest_nonblank

/-- **State-1 phase multi-step for walkLeftZerosThenBlanks.** From
    state 1 with head blank and left side consisting of B blanks
    followed by a non-blank, after B+2 steps halts at the non-blank. -/
theorem walkLeftZerosThenBlanks_state1_halts_through_blanks
    {right : List Symbol} {firstNonblank : Symbol}
    (blanks : Nat) (rest : List Symbol)
    (h_firstNonblank : firstNonblank ≠ Symbol.blank) :
    (steps walkLeftZerosThenBlanks
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨List.replicate blanks Symbol.blank ++ [firstNonblank] ++ rest,
            Symbol.blank, right⟩⟩
        (blanks + 2)).state = MachineState.halted HaltState.accept := by
  induction blanks generalizing right with
  | zero =>
      show (step walkLeftZerosThenBlanks
              (step walkLeftZerosThenBlanks
                ⟨MachineState.running ⟨1, by omega⟩,
                 ⟨[] ++ [firstNonblank] ++ rest, Symbol.blank, right⟩⟩)).state =
            MachineState.halted HaltState.accept
      show (step walkLeftZerosThenBlanks
              (step walkLeftZerosThenBlanks
                ⟨MachineState.running ⟨1, by omega⟩,
                 ⟨firstNonblank :: rest, Symbol.blank, right⟩⟩)).state =
            MachineState.halted HaltState.accept
      have h_step1 :=
        step_walkLeftZerosThenBlanks_state1_blank
          ⟨firstNonblank :: rest, Symbol.blank, right⟩ rfl
      rw [h_step1]
      have h_moveLeft :
          (⟨firstNonblank :: rest, Symbol.blank, right⟩ : Tape).moveLeft =
            ⟨rest, firstNonblank, Symbol.blank :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact congrArg Config.state
        (step_walkLeftZerosThenBlanks_state1_nonblank
          ⟨rest, firstNonblank, Symbol.blank :: right⟩ h_firstNonblank)
  | succ k ih =>
      show (steps walkLeftZerosThenBlanks
              ⟨MachineState.running ⟨1, by omega⟩,
               ⟨List.replicate (k + 1) Symbol.blank ++ [firstNonblank] ++ rest,
                 Symbol.blank, right⟩⟩
              (k + 1 + 2)).state = _
      have h_replicate :
          List.replicate (k + 1) Symbol.blank =
            Symbol.blank :: List.replicate k Symbol.blank := by
        simp [List.replicate]
      rw [h_replicate]
      show (steps walkLeftZerosThenBlanks
              ⟨MachineState.running ⟨1, by omega⟩,
               ⟨Symbol.blank ::
                 (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
                 Symbol.blank, right⟩⟩
              (k + 1 + 2)).state = _
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      change (steps walkLeftZerosThenBlanks
              (step walkLeftZerosThenBlanks
                ⟨MachineState.running ⟨1, by omega⟩,
                 ⟨Symbol.blank ::
                   (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
                   Symbol.blank, right⟩⟩)
              (k + 2)).state = _
      have h_step1 :=
        step_walkLeftZerosThenBlanks_state1_blank
          ⟨Symbol.blank ::
            (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
            Symbol.blank, right⟩ rfl
      rw [h_step1]
      have h_moveLeft :
          (⟨Symbol.blank ::
              (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
              Symbol.blank, right⟩ : Tape).moveLeft =
            ⟨List.replicate k Symbol.blank ++ [firstNonblank] ++ rest,
              Symbol.blank, Symbol.blank :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact ih (right := Symbol.blank :: right)

-- ============================================================================
-- Section 16: extendLeftCounterByK gadget
-- ============================================================================

/-- **`extendLeftCounterByK k`**: a `(k+1)`-state TM that on any
    input writes `k` zeros to the left (states `0..k-1` each writing
    zero + moving left), then in state `k` moves right and halts.

    **Pre-condition:** head is at a blank (the "leftmost edge"
    position past the existing counter). Symbols at the current
    position and to the right are arbitrary (but typically include
    the existing counter to the right of head).

    **Effect:** after `k+1` steps, the tape has `k` more zeros at
    positions `-1..-k` (relative to the original head position).
    Head ends at position `-(k-1)` (the new leftmost zero), or at
    the original position when `k = 0`. -/
def extendLeftCounterByK (k : Nat) : TM (k + 1) where
  start := ⟨0, by omega⟩
  transition := fun q _ =>
    if h_final : q.val = k then
      -- Final state: move right, halt-accept (to land on new leftmost zero).
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.zero
        move  := Direction.right }
    else
      have h_lt : q.val + 1 < k + 1 := by
        have h := q.isLt
        omega
      { nextState := MachineState.running ⟨q.val + 1, h_lt⟩
        write := Symbol.zero
        move  := Direction.left }

/-- extendLeftCounterByK single-step at state i < k: write zero,
    move left, go to state i+1. -/
theorem step_extendLeftCounterByK_advance (k i : Nat) (h_lt : i < k) (t : Tape) :
    step (extendLeftCounterByK k)
        { state := MachineState.running ⟨i, by omega⟩, tape := t } =
      { state := MachineState.running ⟨i + 1, by omega⟩
        tape := (t.write Symbol.zero).moveLeft } := by
  unfold step
  simp only
  show (let tr := (extendLeftCounterByK k).transition ⟨i, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (k + 1))) = _
  have h_ne : i ≠ k := Nat.ne_of_lt h_lt
  show (let tr : Transition (k + 1) :=
          (if _ : i = k then
              { nextState := MachineState.halted HaltState.accept
                write := Symbol.zero
                move := Direction.right }
            else
              { nextState := MachineState.running ⟨i + 1, by omega⟩
                write := Symbol.zero
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (k + 1))) = _
  rw [dif_neg h_ne]
  rfl

/-- extendLeftCounterByK single-step at state k (final): move right,
    halt-accept. -/
theorem step_extendLeftCounterByK_halt (k : Nat) (t : Tape) :
    step (extendLeftCounterByK k)
        { state := MachineState.running ⟨k, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := (t.write Symbol.zero).moveRight } := by
  unfold step
  simp only
  show (let tr := (extendLeftCounterByK k).transition ⟨k, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (k + 1))) = _
  show (let tr : Transition (k + 1) :=
          (if _ : k = k then
              { nextState := MachineState.halted HaltState.accept
                write := Symbol.zero
                move := Direction.right }
            else
              { nextState := MachineState.running ⟨k + 1, by omega⟩
                write := Symbol.zero
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (k + 1))) = _
  rw [dif_pos rfl]
  rfl

/-- **Multi-step accept for extendLeftCounterByK (parameterized by
    remaining steps).** From state `i ≤ k` with `k - i` writes-and-
    moves-left remaining, the TM halt-accepts after `k - i + 1` steps. -/
theorem extendLeftCounterByK_accepts_remaining (k : Nat) :
    ∀ (r : Nat) (i : Nat) (h_eq : i + r = k) (t : Tape),
      (steps (extendLeftCounterByK k)
          { state := MachineState.running ⟨i, by omega⟩, tape := t }
          (r + 1)).state = MachineState.halted HaltState.accept := by
  intro r
  induction r with
  | zero =>
      intro i h_eq t
      have h_i : i = k := by omega
      have h_state_eq :
          (⟨MachineState.running ⟨i, by omega⟩, t⟩ : Config (k+1)) =
          (⟨MachineState.running ⟨k, by omega⟩, t⟩ : Config (k+1)) := by
        congr 1
        congr 1
        apply Fin.ext
        exact h_i
      show (steps (extendLeftCounterByK k)
              { state := MachineState.running ⟨i, by omega⟩, tape := t } 1).state =
            MachineState.halted HaltState.accept
      rw [h_state_eq]
      show (step (extendLeftCounterByK k)
              { state := MachineState.running ⟨k, by omega⟩, tape := t }).state =
            MachineState.halted HaltState.accept
      rw [step_extendLeftCounterByK_halt k t]
  | succ j ih =>
      intro i h_eq t
      have h_lt : i < k := by omega
      have h_step1 := step_extendLeftCounterByK_advance k i h_lt t
      have h_eq_next : (i + 1) + j = k := by omega
      have h_ih := ih (i + 1) h_eq_next (t.write Symbol.zero).moveLeft
      show (steps (extendLeftCounterByK k)
              { state := MachineState.running ⟨i, by omega⟩, tape := t }
              (j + 1 + 1)).state = MachineState.halted HaltState.accept
      rw [show j + 1 + 1 = 1 + (j + 1) from by omega, steps_add]
      show (steps (extendLeftCounterByK k)
              (step (extendLeftCounterByK k)
                ⟨MachineState.running ⟨i, by omega⟩, t⟩)
              (j + 1)).state = _
      rw [h_step1]
      exact h_ih

/-- **Initial-config form:** `extendLeftCounterByK k` halt-accepts on
    every input in `k + 1` steps. -/
theorem extendLeftCounterByK_accepts (k : Nat) (x : BitString) :
    (steps (extendLeftCounterByK k) (initConfig (extendLeftCounterByK k) x)
        (k + 1)).state = MachineState.halted HaltState.accept := by
  show (steps (extendLeftCounterByK k)
          { state := MachineState.running ⟨0, by omega⟩, tape := initTape x }
          (k + 1)).state = MachineState.halted HaltState.accept
  exact extendLeftCounterByK_accepts_remaining k k 0 (by omega) (initTape x)

-- ============================================================================
-- Section 17: Multi-step lemmas for walkLeftBlanksThenZeros
-- ============================================================================

/-- **State-1 phase of `walkLeftBlanksThenZeros`** (similar to
    `walkLeftToBlank_acceptsAt`): from state 1 with head non-blank
    and left side containing only non-blank symbols, halt-accepts
    after `left.length + 2` steps. -/
theorem walkLeftBlanksThenZeros_state1_acceptsAt {right : List Symbol}
    {head : Symbol}
    (left : List Symbol)
    (h_head_nonblank : head ≠ Symbol.blank)
    (h_left_nonblank : ∀ s ∈ left, s ≠ Symbol.blank) :
    (steps walkLeftBlanksThenZeros
        ⟨MachineState.running ⟨1, by omega⟩, ⟨left, head, right⟩⟩
        (left.length + 2)).state = MachineState.halted HaltState.accept := by
  induction left generalizing right head with
  | nil =>
      show (step walkLeftBlanksThenZeros
              (step walkLeftBlanksThenZeros
                ⟨MachineState.running ⟨1, by omega⟩, ⟨[], head, right⟩⟩)).state =
            MachineState.halted HaltState.accept
      have h_step1 := step_walkLeftBlanksThenZeros_state1_nonblank
                        ⟨[], head, right⟩ h_head_nonblank
      rw [h_step1]
      have h_moveLeft :
          (⟨[], head, right⟩ : Tape).moveLeft =
            ⟨[], Symbol.blank, head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact congrArg Config.state
        (step_walkLeftBlanksThenZeros_state1_blank
          ⟨[], Symbol.blank, head :: right⟩ rfl)
  | cons l rest ih =>
      have h_l_nonblank : l ≠ Symbol.blank :=
        h_left_nonblank l (by simp)
      have h_rest_nonblank : ∀ s ∈ rest, s ≠ Symbol.blank :=
        fun s hs => h_left_nonblank s (by simp [hs])
      have h_step1 := step_walkLeftBlanksThenZeros_state1_nonblank
                        ⟨l :: rest, head, right⟩ h_head_nonblank
      have h_moveLeft :
          (⟨l :: rest, head, right⟩ : Tape).moveLeft =
            ⟨rest, l, head :: right⟩ := by
        simp [Tape.moveLeft]
      show (steps walkLeftBlanksThenZeros
              ⟨MachineState.running ⟨1, by omega⟩, ⟨l :: rest, head, right⟩⟩
              (rest.length + 1 + 2)).state = _
      rw [show rest.length + 1 + 2 = 1 + (rest.length + 2) from by omega,
          steps_add]
      show (steps walkLeftBlanksThenZeros
              (step walkLeftBlanksThenZeros
                ⟨MachineState.running ⟨1, by omega⟩, ⟨l :: rest, head, right⟩⟩)
              (rest.length + 2)).state = _
      rw [h_step1, h_moveLeft]
      exact ih (right := head :: right) (head := l) h_l_nonblank h_rest_nonblank

-- ============================================================================
-- Section 18: walkRightToNonblank and walkLeftToNonblank gadgets
-- ============================================================================

/-- **`walkRightToNonblank`**: a 1-state TM that walks right while
    reading blank, halts at the first non-blank symbol (head stays
    on the non-blank).

    Used by counter-prepender's Phase A "find next x cell" step. -/
def walkRightToNonblank : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    match r with
    | Symbol.blank =>
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.blank
          move  := Direction.right }
    | s =>
        { nextState := MachineState.halted HaltState.accept
          write := s
          move  := Direction.stay }

/-- One step of walkRightToNonblank when reading blank: move right, stay. -/
theorem step_walkRightToNonblank_blank (t : Tape) (h : t.head = Symbol.blank) :
    step walkRightToNonblank
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := walkRightToNonblank.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 1) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- One step of walkRightToNonblank when reading non-blank: halt-accept, stay. -/
theorem step_walkRightToNonblank_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step walkRightToNonblank
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkRightToNonblank.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.zero) Direction.stay } : Config 1) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkRightToNonblank.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.one) Direction.stay } : Config 1) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkRightToNonblank.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 1) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- **`walkLeftToNonblank`**: mirror of walkRightToNonblank. -/
def walkLeftToNonblank : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    match r with
    | Symbol.blank =>
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.blank
          move  := Direction.left }
    | s =>
        { nextState := MachineState.halted HaltState.accept
          write := s
          move  := Direction.stay }

/-- One step of walkLeftToNonblank when reading blank: move left, stay. -/
theorem step_walkLeftToNonblank_blank (t : Tape) (h : t.head = Symbol.blank) :
    step walkLeftToNonblank
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftToNonblank.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 1) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- One step of walkLeftToNonblank when reading non-blank: halt-accept, stay. -/
theorem step_walkLeftToNonblank_nonblank (t : Tape) (h : t.head ≠ Symbol.blank) :
    step walkLeftToNonblank
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftToNonblank.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.zero) Direction.stay } : Config 1) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftToNonblank.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.one) Direction.stay } : Config 1) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftToNonblank.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 1) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- **Multi-step accept for walkRightToNonblank.** From state 0 with
    head blank and right side `(K blanks) ++ [non-blank] ++ rest`,
    after `K + 2` steps the TM halts at the first non-blank. -/
theorem walkRightToNonblank_acceptsAt
    {left : List Symbol} (K : Nat) (firstNonblank : Symbol) (rest : List Symbol)
    (h_firstNonblank : firstNonblank ≠ Symbol.blank) :
    (steps walkRightToNonblank
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨left, Symbol.blank,
            List.replicate K Symbol.blank ++ [firstNonblank] ++ rest⟩⟩
        (K + 2)).state = MachineState.halted HaltState.accept := by
  induction K generalizing left with
  | zero =>
      show (step walkRightToNonblank
              (step walkRightToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨left, Symbol.blank, [] ++ [firstNonblank] ++ rest⟩⟩)).state =
            MachineState.halted HaltState.accept
      show (step walkRightToNonblank
              (step walkRightToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨left, Symbol.blank, firstNonblank :: rest⟩⟩)).state =
            MachineState.halted HaltState.accept
      have h_step1 :=
        step_walkRightToNonblank_blank ⟨left, Symbol.blank, firstNonblank :: rest⟩ rfl
      rw [h_step1]
      have h_moveRight :
          (⟨left, Symbol.blank, firstNonblank :: rest⟩ : Tape).moveRight =
            ⟨Symbol.blank :: left, firstNonblank, rest⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight]
      exact congrArg Config.state
        (step_walkRightToNonblank_nonblank
          ⟨Symbol.blank :: left, firstNonblank, rest⟩ h_firstNonblank)
  | succ k ih =>
      show (steps walkRightToNonblank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨left, Symbol.blank,
                 List.replicate (k + 1) Symbol.blank ++ [firstNonblank] ++ rest⟩⟩
              (k + 1 + 2)).state = _
      have h_replicate :
          List.replicate (k + 1) Symbol.blank =
            Symbol.blank :: List.replicate k Symbol.blank := by
        simp [List.replicate]
      rw [h_replicate]
      show (steps walkRightToNonblank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨left, Symbol.blank,
                 Symbol.blank ::
                   (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩⟩
              (k + 1 + 2)).state = _
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      change (steps walkRightToNonblank
              (step walkRightToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨left, Symbol.blank,
                   Symbol.blank ::
                     (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩⟩)
              (k + 2)).state = _
      have h_step1 :=
        step_walkRightToNonblank_blank
          ⟨left, Symbol.blank,
            Symbol.blank ::
              (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩ rfl
      rw [h_step1]
      have h_moveRight :
          (⟨left, Symbol.blank,
              Symbol.blank ::
                (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩ : Tape).moveRight =
            ⟨Symbol.blank :: left, Symbol.blank,
              List.replicate k Symbol.blank ++ [firstNonblank] ++ rest⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight]
      exact ih (left := Symbol.blank :: left)

/-- **Tape post-condition for `walkRightToNonblank`.** Mirror of
    `walkLeftToNonblank_tape_at`: after `K + 2` steps from a config with
    head at a blank, `K` further blanks to its right, then `firstNonblank`,
    the head lands on `firstNonblank` (right = `rest`) with the `K + 1`
    traversed blanks pushed onto the left. -/
theorem walkRightToNonblank_tape_at
    {left : List Symbol} (K : Nat) (firstNonblank : Symbol) (rest : List Symbol)
    (h_firstNonblank : firstNonblank ≠ Symbol.blank) :
    (steps walkRightToNonblank
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨left, Symbol.blank,
            List.replicate K Symbol.blank ++ [firstNonblank] ++ rest⟩⟩
        (K + 2)).tape =
      ⟨List.replicate (K + 1) Symbol.blank ++ left, firstNonblank, rest⟩ := by
  have hb : ∀ (n : Nat) (l : List Symbol),
      List.replicate n Symbol.blank ++ Symbol.blank :: l =
        List.replicate (n + 1) Symbol.blank ++ l := by
    intro n
    induction n with
    | zero => intro l; rfl
    | succ m ihm =>
        intro l
        show (Symbol.blank :: List.replicate m Symbol.blank) ++ Symbol.blank :: l =
             (Symbol.blank :: List.replicate (m + 1) Symbol.blank) ++ l
        rw [List.cons_append, List.cons_append, ihm l]
  induction K generalizing left with
  | zero =>
      show (step walkRightToNonblank
              (step walkRightToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨left, Symbol.blank, [] ++ [firstNonblank] ++ rest⟩⟩)).tape = _
      show (step walkRightToNonblank
              (step walkRightToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨left, Symbol.blank, firstNonblank :: rest⟩⟩)).tape = _
      rw [step_walkRightToNonblank_blank ⟨left, Symbol.blank, firstNonblank :: rest⟩ rfl]
      have h_moveRight :
          (⟨left, Symbol.blank, firstNonblank :: rest⟩ : Tape).moveRight =
            ⟨Symbol.blank :: left, firstNonblank, rest⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight,
          step_walkRightToNonblank_nonblank
            ⟨Symbol.blank :: left, firstNonblank, rest⟩ h_firstNonblank]
      rfl
  | succ k ih =>
      show (steps walkRightToNonblank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨left, Symbol.blank,
                 List.replicate (k + 1) Symbol.blank ++ [firstNonblank] ++ rest⟩⟩
              (k + 1 + 2)).tape = _
      have h_replicate :
          List.replicate (k + 1) Symbol.blank =
            Symbol.blank :: List.replicate k Symbol.blank := by
        simp [List.replicate_succ]
      rw [h_replicate]
      show (steps walkRightToNonblank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨left, Symbol.blank,
                 Symbol.blank ::
                   (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩⟩
              (k + 1 + 2)).tape = _
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      change (steps walkRightToNonblank
              (step walkRightToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨left, Symbol.blank,
                   Symbol.blank ::
                     (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩⟩)
              (k + 2)).tape = _
      rw [step_walkRightToNonblank_blank
            ⟨left, Symbol.blank,
              Symbol.blank ::
                (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩ rfl]
      have h_moveRight :
          (⟨left, Symbol.blank,
              Symbol.blank ::
                (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest)⟩ : Tape).moveRight =
            ⟨Symbol.blank :: left, Symbol.blank,
              List.replicate k Symbol.blank ++ [firstNonblank] ++ rest⟩ := by
        simp [Tape.moveRight]
      rw [h_moveRight, ih (left := Symbol.blank :: left)]
      congr 1
      rw [hb (k + 1) left]

/-- **`walkRightToNonblank` running invariant.** From head at a blank with
    `K` further blanks then a non-blank on the right, the machine is still
    running at state 0 for all `i ≤ K + 1` (halt occurs at `K + 2`). -/
theorem walkRightToNonblank_running_at (i : Nat) :
    ∀ (left : List Symbol) (K : Nat) (firstNonblank : Symbol) (rest : List Symbol),
      firstNonblank ≠ Symbol.blank →
      i ≤ K + 1 →
      (steps walkRightToNonblank
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨left, Symbol.blank,
              List.replicate K Symbol.blank ++ [firstNonblank] ++ rest⟩⟩
          i).state = MachineState.running ⟨0, by omega⟩ := by
  induction i with
  | zero => intros; rfl
  | succ k ih =>
      intros left K firstNonblank rest h_fnb h_le
      rw [show k + 1 = 1 + k from by omega, steps_add]
      show (steps walkRightToNonblank
              (step walkRightToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨left, Symbol.blank,
                    List.replicate K Symbol.blank ++ [firstNonblank] ++ rest⟩⟩) k).state = _
      rw [step_walkRightToNonblank_blank
            ⟨left, Symbol.blank,
              List.replicate K Symbol.blank ++ [firstNonblank] ++ rest⟩ rfl]
      cases K with
      | zero =>
          have h_k : k = 0 := by omega
          subst h_k
          have h_moveRight :
              (⟨left, Symbol.blank,
                  List.replicate 0 Symbol.blank ++ [firstNonblank] ++ rest⟩ : Tape).moveRight =
                ⟨Symbol.blank :: left, firstNonblank, rest⟩ := by
            simp [Tape.moveRight]
          rw [h_moveRight]
          rfl
      | succ m =>
          have h_moveRight :
              (⟨left, Symbol.blank,
                  List.replicate (m + 1) Symbol.blank ++ [firstNonblank] ++ rest⟩ : Tape).moveRight =
                ⟨Symbol.blank :: left, Symbol.blank,
                  List.replicate m Symbol.blank ++ [firstNonblank] ++ rest⟩ := by
            simp [Tape.moveRight, List.replicate_succ]
          rw [h_moveRight]
          exact ih (Symbol.blank :: left) m firstNonblank rest h_fnb (by omega)

/-- **Multi-step accept for walkLeftToNonblank.** Mirror of
    `walkRightToNonblank_acceptsAt`. -/
theorem walkLeftToNonblank_acceptsAt
    {right : List Symbol} (K : Nat) (firstNonblank : Symbol) (rest : List Symbol)
    (h_firstNonblank : firstNonblank ≠ Symbol.blank) :
    (steps walkLeftToNonblank
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate K Symbol.blank ++ [firstNonblank] ++ rest,
            Symbol.blank, right⟩⟩
        (K + 2)).state = MachineState.halted HaltState.accept := by
  induction K generalizing right with
  | zero =>
      show (step walkLeftToNonblank
              (step walkLeftToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨[] ++ [firstNonblank] ++ rest, Symbol.blank, right⟩⟩)).state =
            MachineState.halted HaltState.accept
      show (step walkLeftToNonblank
              (step walkLeftToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨firstNonblank :: rest, Symbol.blank, right⟩⟩)).state =
            MachineState.halted HaltState.accept
      have h_step1 :=
        step_walkLeftToNonblank_blank ⟨firstNonblank :: rest, Symbol.blank, right⟩ rfl
      rw [h_step1]
      have h_moveLeft :
          (⟨firstNonblank :: rest, Symbol.blank, right⟩ : Tape).moveLeft =
            ⟨rest, firstNonblank, Symbol.blank :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact congrArg Config.state
        (step_walkLeftToNonblank_nonblank
          ⟨rest, firstNonblank, Symbol.blank :: right⟩ h_firstNonblank)
  | succ k ih =>
      show (steps walkLeftToNonblank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨List.replicate (k + 1) Symbol.blank ++ [firstNonblank] ++ rest,
                 Symbol.blank, right⟩⟩
              (k + 1 + 2)).state = _
      have h_replicate :
          List.replicate (k + 1) Symbol.blank =
            Symbol.blank :: List.replicate k Symbol.blank := by
        simp [List.replicate]
      rw [h_replicate]
      show (steps walkLeftToNonblank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨Symbol.blank ::
                 (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
                 Symbol.blank, right⟩⟩
              (k + 1 + 2)).state = _
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      change (steps walkLeftToNonblank
              (step walkLeftToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨Symbol.blank ::
                   (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
                   Symbol.blank, right⟩⟩)
              (k + 2)).state = _
      have h_step1 :=
        step_walkLeftToNonblank_blank
          ⟨Symbol.blank ::
            (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
            Symbol.blank, right⟩ rfl
      rw [h_step1]
      have h_moveLeft :
          (⟨Symbol.blank ::
              (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
              Symbol.blank, right⟩ : Tape).moveLeft =
            ⟨List.replicate k Symbol.blank ++ [firstNonblank] ++ rest,
              Symbol.blank, Symbol.blank :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft]
      exact ih (right := Symbol.blank :: right)

/-- **Tape post-condition for `walkLeftToNonblank`.** Mirror of
    `walkLeftToNonblank_acceptsAt`: after `K + 2` steps from a config with
    head at a blank, `K` further blanks to its left, then `firstNonblank`,
    the head lands on `firstNonblank` (left = `rest`) with the `K + 1`
    traversed blanks pushed onto the right. -/
theorem walkLeftToNonblank_tape_at
    {right : List Symbol} (K : Nat) (firstNonblank : Symbol) (rest : List Symbol)
    (h_firstNonblank : firstNonblank ≠ Symbol.blank) :
    (steps walkLeftToNonblank
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate K Symbol.blank ++ [firstNonblank] ++ rest,
            Symbol.blank, right⟩⟩
        (K + 2)).tape =
      ⟨rest, firstNonblank, List.replicate (K + 1) Symbol.blank ++ right⟩ := by
  -- Tail-append identity for `replicate`, proved inline (no mathlib).
  have hb : ∀ (n : Nat) (r : List Symbol),
      List.replicate n Symbol.blank ++ Symbol.blank :: r =
        List.replicate (n + 1) Symbol.blank ++ r := by
    intro n
    induction n with
    | zero => intro r; rfl
    | succ m ihm =>
        intro r
        show (Symbol.blank :: List.replicate m Symbol.blank) ++ Symbol.blank :: r =
             (Symbol.blank :: List.replicate (m + 1) Symbol.blank) ++ r
        rw [List.cons_append, List.cons_append, ihm r]
  induction K generalizing right with
  | zero =>
      show (step walkLeftToNonblank
              (step walkLeftToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨[] ++ [firstNonblank] ++ rest, Symbol.blank, right⟩⟩)).tape = _
      show (step walkLeftToNonblank
              (step walkLeftToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨firstNonblank :: rest, Symbol.blank, right⟩⟩)).tape = _
      rw [step_walkLeftToNonblank_blank ⟨firstNonblank :: rest, Symbol.blank, right⟩ rfl]
      have h_moveLeft :
          (⟨firstNonblank :: rest, Symbol.blank, right⟩ : Tape).moveLeft =
            ⟨rest, firstNonblank, Symbol.blank :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft,
          step_walkLeftToNonblank_nonblank
            ⟨rest, firstNonblank, Symbol.blank :: right⟩ h_firstNonblank]
      rfl
  | succ k ih =>
      show (steps walkLeftToNonblank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨List.replicate (k + 1) Symbol.blank ++ [firstNonblank] ++ rest,
                 Symbol.blank, right⟩⟩
              (k + 1 + 2)).tape = _
      have h_replicate :
          List.replicate (k + 1) Symbol.blank =
            Symbol.blank :: List.replicate k Symbol.blank := by
        simp [List.replicate_succ]
      rw [h_replicate]
      show (steps walkLeftToNonblank
              ⟨MachineState.running ⟨0, by omega⟩,
               ⟨Symbol.blank ::
                 (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
                 Symbol.blank, right⟩⟩
              (k + 1 + 2)).tape = _
      rw [show k + 1 + 2 = 1 + (k + 2) from by omega, steps_add]
      change (steps walkLeftToNonblank
              (step walkLeftToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                 ⟨Symbol.blank ::
                   (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
                   Symbol.blank, right⟩⟩)
              (k + 2)).tape = _
      rw [step_walkLeftToNonblank_blank
            ⟨Symbol.blank ::
              (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
              Symbol.blank, right⟩ rfl]
      have h_moveLeft :
          (⟨Symbol.blank ::
              (List.replicate k Symbol.blank ++ [firstNonblank] ++ rest),
              Symbol.blank, right⟩ : Tape).moveLeft =
            ⟨List.replicate k Symbol.blank ++ [firstNonblank] ++ rest,
              Symbol.blank, Symbol.blank :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_moveLeft, ih (right := Symbol.blank :: right)]
      congr 1
      rw [hb (k + 1) right]

/-- **`walkLeftToNonblank` running invariant.** Mirror of
    `walkRightToNonblank_running_at`: from head at a blank with `K`
    further blanks then a non-blank on the left, the machine is still
    running at state 0 for all `i ≤ K + 1` (halt occurs at `K + 2`). -/
theorem walkLeftToNonblank_running_at (i : Nat) :
    ∀ (right : List Symbol) (K : Nat) (firstNonblank : Symbol) (rest : List Symbol),
      firstNonblank ≠ Symbol.blank →
      i ≤ K + 1 →
      (steps walkLeftToNonblank
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨List.replicate K Symbol.blank ++ [firstNonblank] ++ rest,
              Symbol.blank, right⟩⟩
          i).state = MachineState.running ⟨0, by omega⟩ := by
  induction i with
  | zero => intros; rfl
  | succ k ih =>
      intros right K firstNonblank rest h_fnb h_le
      rw [show k + 1 = 1 + k from by omega, steps_add]
      show (steps walkLeftToNonblank
              (step walkLeftToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨List.replicate K Symbol.blank ++ [firstNonblank] ++ rest,
                    Symbol.blank, right⟩⟩) k).state = _
      rw [step_walkLeftToNonblank_blank
            ⟨List.replicate K Symbol.blank ++ [firstNonblank] ++ rest,
              Symbol.blank, right⟩ rfl]
      cases K with
      | zero =>
          have h_k : k = 0 := by omega
          subst h_k
          have h_moveLeft :
              (⟨List.replicate 0 Symbol.blank ++ [firstNonblank] ++ rest,
                  Symbol.blank, right⟩ : Tape).moveLeft =
                ⟨rest, firstNonblank, Symbol.blank :: right⟩ := by
            simp [Tape.moveLeft]
          rw [h_moveLeft]
          rfl
      | succ m =>
          have h_moveLeft :
              (⟨List.replicate (m + 1) Symbol.blank ++ [firstNonblank] ++ rest,
                  Symbol.blank, right⟩ : Tape).moveLeft =
                ⟨List.replicate m Symbol.blank ++ [firstNonblank] ++ rest,
                  Symbol.blank, Symbol.blank :: right⟩ := by
            simp [Tape.moveLeft, List.replicate_succ]
          rw [h_moveLeft]
          exact ih (Symbol.blank :: right) m firstNonblank rest h_fnb (by omega)

-- ============================================================================
-- Section 19: Composite gadgets via seq
-- ============================================================================

/-- **`consumeAndWalkRightToNonblank`**: a composite TM that writes
    blank at the current position (consuming it), then walks right
    past blanks until reading a non-blank, then halts.

    Implemented via `seq (writeAndHalt blank stay) walkRightToNonblank`.

    Used by counter-prepender's Phase A: after processing an x cell,
    consume it and advance to the next intact x cell. -/
def consumeAndWalkRightToNonblank : TM (1 + 1) :=
  seq (writeAndHalt Symbol.blank Direction.stay) walkRightToNonblank

/-- **Accept claim for consumeAndWalkRightToNonblank** when applied
    to a BitString with at least two non-blank cells:
    consumeAndWalkRightToNonblank halts in 3 steps from initConfig
    on `b :: r :: rest`. (After 1 step of writeAndHalt + 2 steps of
    walkRightToNonblank.) -/
theorem consumeAndWalkRightToNonblank_accepts_two_bits
    (b r : PNP.Strings.Bit) (rest : BitString) :
    acceptsIn consumeAndWalkRightToNonblank (b :: r :: rest) 3 := by
  show acceptsIn (seq (writeAndHalt Symbol.blank Direction.stay) walkRightToNonblank)
        (b :: r :: rest) 3
  show acceptsIn (seq (writeAndHalt Symbol.blank Direction.stay) walkRightToNonblank)
        (b :: r :: rest) (0 + 1 + 2)
  refine seq_acceptsIn_of_chain
    (writeAndHalt Symbol.blank Direction.stay)
    walkRightToNonblank
    (b :: r :: rest) 0 ?_ ?_ 2 ?_
  · -- h_run : ∀ i ≤ 0, ∃ q, (steps M₁ ... i).state = running q.
    intro i hi
    have h_i : i = 0 := Nat.eq_zero_of_le_zero hi
    subst h_i
    exact ⟨⟨0, by omega⟩, rfl⟩
  · -- h_acc_next : (steps M₁ ... 1).state = halted accept.
    exact writeAndHalt_accepts Symbol.blank Direction.stay (b :: r :: rest)
  · -- h_M₂_acc : acceptsFromConfigIn walkRightToNonblank ⟨running M₂.start, M₁'s_post_tape⟩ 2.
    -- Compute M₁'s post-tape: writeAndHalt blank stay overwrites head with blank.
    -- initTape (b :: r :: rest) = ⟨[], bitToSymbol b, (r :: rest).map bitToSymbol⟩.
    -- After step 1: ⟨[], blank, (r :: rest).map bitToSymbol⟩.
    -- From this config, walkRightToNonblank takes 2 steps to halt at r.
    refine ⟨2, Nat.le_refl _, ?_⟩
    -- The seq's M₂ starts at ⟨running 0, ⟨[], blank, (r::rest).map bitToSymbol⟩⟩.
    -- But seq_acceptsIn_of_chain gives us
    --   (steps M₂ ⟨running M₂.start, (steps M₁ (initConfig M₁ x) 1).tape⟩ 2)
    -- We need to show this halts.
    -- Just compute (steps M₁ (initConfig M₁ (b :: r :: rest)) 1).tape.
    have h_initTape :
        initTape (b :: r :: rest) =
          ⟨[], bitToSymbol b, (r :: rest).map bitToSymbol⟩ := rfl
    have h_step1 :=
      step_writeAndHalt Symbol.blank Direction.stay (initTape (b :: r :: rest))
    -- After M₁'s step 1: tape = (initTape (b::r::rest)).write blank = ⟨[], blank, (r::rest).map⟩
    -- since Direction.stay means applyMove just returns the tape as-is.
    -- Now M₂ from ⟨running 0, ⟨[], blank, (r::rest).map⟩⟩.
    -- Step 1: blank, move right. After: ⟨[blank], bitToSymbol r, rest.map⟩.
    -- Step 2: bitToSymbol r (non-blank), halt.
    have h_M1_post :
        (steps (writeAndHalt Symbol.blank Direction.stay)
          (initConfig (writeAndHalt Symbol.blank Direction.stay) (b :: r :: rest)) 1).tape =
          ⟨[], Symbol.blank, (r :: rest).map bitToSymbol⟩ := by
      show (step (writeAndHalt Symbol.blank Direction.stay)
              (initConfig (writeAndHalt Symbol.blank Direction.stay) (b :: r :: rest))).tape =
              ⟨[], Symbol.blank, (r :: rest).map bitToSymbol⟩
      show (step (writeAndHalt Symbol.blank Direction.stay)
              { state := MachineState.running ⟨0, by omega⟩
                tape := initTape (b :: r :: rest) }).tape = _
      rw [step_writeAndHalt Symbol.blank Direction.stay (initTape (b :: r :: rest))]
      show ((initTape (b :: r :: rest)).write Symbol.blank : Tape) = _
      rw [h_initTape]
      rfl
    rw [h_M1_post]
    -- Now show walkRightToNonblank halts in 2 steps from ⟨running 0, ⟨[], blank, (r::rest).map⟩⟩.
    show (steps walkRightToNonblank
            ⟨MachineState.running walkRightToNonblank.start,
              ⟨[], Symbol.blank, (r :: rest).map bitToSymbol⟩⟩ 2).state =
          MachineState.halted HaltState.accept
    show (steps walkRightToNonblank
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨[], Symbol.blank, (r :: rest).map bitToSymbol⟩⟩ 2).state =
          MachineState.halted HaltState.accept
    show (step walkRightToNonblank
            (step walkRightToNonblank
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨[], Symbol.blank, (r :: rest).map bitToSymbol⟩⟩)).state =
          MachineState.halted HaltState.accept
    rw [step_walkRightToNonblank_blank
          ⟨[], Symbol.blank, (r :: rest).map bitToSymbol⟩ rfl]
    -- After step 1: moveRight on ⟨[], blank, (r::rest).map⟩.
    have h_moveRight :
        (⟨[], Symbol.blank, (r :: rest).map bitToSymbol⟩ : Tape).moveRight =
          ⟨[Symbol.blank], bitToSymbol r, rest.map bitToSymbol⟩ := by
      simp [Tape.moveRight, List.map]
    rw [h_moveRight]
    -- Step 2: head = bitToSymbol r (non-blank), halt.
    exact congrArg Config.state
      (step_walkRightToNonblank_nonblank
        ⟨[Symbol.blank], bitToSymbol r, rest.map bitToSymbol⟩
        (bitToSymbol_ne_blank r))

-- ============================================================================
-- Section 20: copyAdjacentBit — copy head's bit to position one-right
-- ============================================================================

/-- **`copyAdjacentBit`**: a 4-state TM that reads the head's symbol,
    moves right, and writes that same symbol there.

    Transitions:
    - State 0 (dispatch): read head. If zero → go state 1, move right.
      If one → go state 2, move right. If blank → go state 3, move right.
      (Source is preserved by writing the same symbol read.)
    - State 1: write zero, halt-accept.
    - State 2: write one, halt-accept.
    - State 3: write blank (preserve), halt-accept. (No-op if dest was blank.)

    Used by counter-prepender's Phase 0 (copy x to scratch region).
    For non-adjacent copy, can be composed with walks to get the
    head to the right destination first. -/
def copyAdjacentBit : TM 4 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      -- State 0: read head, dispatch based on symbol, preserve, move right.
      match r with
      | Symbol.zero =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := Symbol.zero
            move  := Direction.right }
      | Symbol.one =>
          { nextState := MachineState.running ⟨2, by omega⟩
            write := Symbol.one
            move  := Direction.right }
      | Symbol.blank =>
          { nextState := MachineState.running ⟨3, by omega⟩
            write := Symbol.blank
            move  := Direction.right }
      | Symbol.mark =>
          -- WTF Wave 2: mark routes to state 3 (treat like blank for copy).
          { nextState := MachineState.running ⟨3, by omega⟩
            write := Symbol.mark
            move  := Direction.right }
    else if q.val = 1 then
      -- State 1: write zero, halt-accept.
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.zero
        move  := Direction.stay }
    else if q.val = 2 then
      -- State 2: write one, halt-accept.
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.one
        move  := Direction.stay }
    else
      -- State 3: write blank (no actual change if destination was blank).
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.blank
        move  := Direction.stay }

/-- copyAdjacentBit state 0 on zero: preserve, move right, go state 1. -/
theorem step_copyAdjacentBit_state0_zero (t : Tape) (h : t.head = Symbol.zero) :
    step copyAdjacentBit
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBit.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.zero from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.zero) Direction.right } : Config 4) = _
  have h_write : t.write Symbol.zero = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- copyAdjacentBit state 0 on one: preserve, move right, go state 2. -/
theorem step_copyAdjacentBit_state0_one (t : Tape) (h : t.head = Symbol.one) :
    step copyAdjacentBit
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨2, by omega⟩, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBit.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.one from h]
  show ({ state := MachineState.running ⟨2, by omega⟩
          tape := applyMove (t.write Symbol.one) Direction.right } : Config 4) = _
  have h_write : t.write Symbol.one = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- copyAdjacentBit state 1: write zero, halt. -/
theorem step_copyAdjacentBit_state1 (t : Tape) :
    step copyAdjacentBit
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.zero } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBit.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rfl

/-- copyAdjacentBit state 2: write one, halt. -/
theorem step_copyAdjacentBit_state2 (t : Tape) :
    step copyAdjacentBit
        { state := MachineState.running ⟨2, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.one } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBit.transition ⟨2, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rfl

/-- **copyAdjacentBit halts in 2 steps on a zero-headed tape**,
    writing the source's zero to the position immediately right. -/
theorem copyAdjacentBit_accepts_zero (t : Tape) (h : t.head = Symbol.zero) :
    (steps copyAdjacentBit
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ 2).state =
      MachineState.halted HaltState.accept := by
  show (step copyAdjacentBit
          (step copyAdjacentBit
            ⟨MachineState.running ⟨0, by omega⟩, t⟩)).state =
        MachineState.halted HaltState.accept
  rw [step_copyAdjacentBit_state0_zero t h]
  exact congrArg Config.state (step_copyAdjacentBit_state1 t.moveRight)

/-- **copyAdjacentBit halts in 2 steps on a one-headed tape**. -/
theorem copyAdjacentBit_accepts_one (t : Tape) (h : t.head = Symbol.one) :
    (steps copyAdjacentBit
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ 2).state =
      MachineState.halted HaltState.accept := by
  show (step copyAdjacentBit
          (step copyAdjacentBit
            ⟨MachineState.running ⟨0, by omega⟩, t⟩)).state =
        MachineState.halted HaltState.accept
  rw [step_copyAdjacentBit_state0_one t h]
  exact congrArg Config.state (step_copyAdjacentBit_state2 t.moveRight)

/-- copyAdjacentBit state 0 on blank: preserve, move right, go state 3. -/
theorem step_copyAdjacentBit_state0_blank (t : Tape) (h : t.head = Symbol.blank) :
    step copyAdjacentBit
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨3, by omega⟩, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBit.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨3, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 4) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- copyAdjacentBit state 3: write blank, halt. -/
theorem step_copyAdjacentBit_state3 (t : Tape) :
    step copyAdjacentBit
        { state := MachineState.running ⟨3, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.blank } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBit.transition ⟨3, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rfl

/-- **copyAdjacentBit halts in 2 steps on a blank-headed tape**.
    This is the no-op branch — writes blank to the adjacent cell
    regardless of its prior contents. (Used when the source position
    has no bit to copy; the destination just becomes blank, matching
    the "preserve blank" semantics.) -/
theorem copyAdjacentBit_accepts_blank (t : Tape) (h : t.head = Symbol.blank) :
    (steps copyAdjacentBit
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ 2).state =
      MachineState.halted HaltState.accept := by
  show (step copyAdjacentBit
          (step copyAdjacentBit
            ⟨MachineState.running ⟨0, by omega⟩, t⟩)).state =
        MachineState.halted HaltState.accept
  rw [step_copyAdjacentBit_state0_blank t h]
  exact congrArg Config.state (step_copyAdjacentBit_state3 t.moveRight)

-- ============================================================================
-- Section 21: Composite — writeSentinelAfterX
-- ============================================================================

/-- **`writeSentinelAfterX`**: a composite gadget that finds the end
    of x (first trailing blank) and writes a `one` sentinel
    immediately after (at position |x| + 1).

    Implemented as:
    `seq walkRightToBlank (seq (moveRightFixedTimes 1) (writeAndHalt one stay))`.

    After running: head is at position |x|+1 with symbol `one`.
    Positions 0..|x|-1: x's bits intact.
    Position |x|: original delimiter blank.
    Position |x|+1: the new sentinel `one`. -/
def writeSentinelAfterX : TM (1 + (2 + 1)) :=
  seq walkRightToBlank
    (seq (moveRightFixedTimes 1) (writeAndHalt Symbol.one Direction.stay))

-- ============================================================================
-- Section 22: moveLeftFixedTimes (mirror of moveRightFixedTimes)
-- ============================================================================

/-- **`moveLeftFixedTimes n`**: mirror of `moveRightFixedTimes`. An
    `(n+1)`-state TM that on any input walks left exactly `n` times
    (preserving symbols) and then halt-accepts.

    Step count: `n + 1` (one step per state). Used by counter-
    prepender for "walk left by a known fixed amount". -/
def moveLeftFixedTimes (n : Nat) : TM (n + 1) where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if h_final : q.val = n then
      { nextState := MachineState.halted HaltState.accept
        write := r
        move  := Direction.stay }
    else
      have h_lt : q.val + 1 < n + 1 := by
        have h := q.isLt
        omega
      { nextState := MachineState.running ⟨q.val + 1, h_lt⟩
        write := r
        move  := Direction.left }

/-- moveLeftFixedTimes single-step at state i < n: preserve, move left,
    go to state i+1. -/
theorem step_moveLeftFixedTimes_advance (n i : Nat) (h_lt : i < n) (t : Tape) :
    step (moveLeftFixedTimes n)
        { state := MachineState.running ⟨i, by omega⟩, tape := t } =
      { state := MachineState.running ⟨i + 1, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := (moveLeftFixedTimes n).transition ⟨i, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (n + 1))) = _
  have h_ne : i ≠ n := Nat.ne_of_lt h_lt
  show (let tr : Transition (n + 1) :=
          (if _ : i = n then
              { nextState := MachineState.halted HaltState.accept
                write := t.read
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨i + 1, by omega⟩
                write := t.read
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (n + 1))) = _
  rw [dif_neg h_ne]
  show ({ state := MachineState.running ⟨i + 1, by omega⟩
          tape := applyMove (t.write t.read) Direction.left } : Config (n + 1)) = _
  have h_write : t.write t.read = t := Tape.write_read t
  rw [h_write]; rfl

/-- moveLeftFixedTimes single-step at state n (final): preserve, stay, halt. -/
theorem step_moveLeftFixedTimes_halt (n : Nat) (t : Tape) :
    step (moveLeftFixedTimes n)
        { state := MachineState.running ⟨n, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  show (let tr := (moveLeftFixedTimes n).transition ⟨n, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (n + 1))) = _
  show (let tr : Transition (n + 1) :=
          (if _ : n = n then
              { nextState := MachineState.halted HaltState.accept
                write := t.read
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨n + 1, by omega⟩
                write := t.read
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (n + 1))) = _
  rw [dif_pos rfl]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write t.read) Direction.stay } : Config (n + 1)) = _
  show ({ state := MachineState.halted HaltState.accept
          tape := t.write t.read } : Config (n + 1)) = _
  rw [Tape.write_read]

/-- Multi-step accept for moveLeftFixedTimes (remaining-steps form). -/
theorem moveLeftFixedTimes_accepts_remaining (n : Nat) :
    ∀ (r : Nat) (i : Nat) (h_eq : i + r = n) (t : Tape),
      (steps (moveLeftFixedTimes n)
          { state := MachineState.running ⟨i, by omega⟩, tape := t }
          (r + 1)).state = MachineState.halted HaltState.accept := by
  intro r
  induction r with
  | zero =>
      intro i h_eq t
      have h_i : i = n := by omega
      have h_state_eq :
          (⟨MachineState.running ⟨i, by omega⟩, t⟩ : Config (n+1)) =
          (⟨MachineState.running ⟨n, by omega⟩, t⟩ : Config (n+1)) := by
        congr 1
        congr 1
        apply Fin.ext
        exact h_i
      show (steps (moveLeftFixedTimes n)
              { state := MachineState.running ⟨i, by omega⟩, tape := t } 1).state =
            MachineState.halted HaltState.accept
      rw [h_state_eq]
      show (step (moveLeftFixedTimes n)
              { state := MachineState.running ⟨n, by omega⟩, tape := t }).state =
            MachineState.halted HaltState.accept
      rw [step_moveLeftFixedTimes_halt n t]
  | succ k ih =>
      intro i h_eq t
      have h_lt : i < n := by omega
      have h_step1 := step_moveLeftFixedTimes_advance n i h_lt t
      have h_eq_next : (i + 1) + k = n := by omega
      have h_ih := ih (i + 1) h_eq_next t.moveLeft
      show (steps (moveLeftFixedTimes n)
              { state := MachineState.running ⟨i, by omega⟩, tape := t }
              (k + 1 + 1)).state = MachineState.halted HaltState.accept
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, steps_add]
      change (steps (moveLeftFixedTimes n)
              (step (moveLeftFixedTimes n)
                ⟨MachineState.running ⟨i, by omega⟩, t⟩)
              (k + 1)).state = _
      rw [h_step1]
      exact h_ih

/-- moveLeftFixedTimes halts on every BitString input in n+1 steps. -/
theorem moveLeftFixedTimes_accepts (n : Nat) (x : BitString) :
    (steps (moveLeftFixedTimes n) (initConfig (moveLeftFixedTimes n) x)
        (n + 1)).state = MachineState.halted HaltState.accept := by
  show (steps (moveLeftFixedTimes n)
          { state := MachineState.running ⟨0, by omega⟩, tape := initTape x }
          (n + 1)).state = MachineState.halted HaltState.accept
  exact moveLeftFixedTimes_accepts_remaining n n 0 (by omega) (initTape x)

/-- **Tape post-condition for `moveLeftFixedTimes` (remaining-steps form).**
    Mirror of `moveRightFixedTimes_tape_remaining`: from state `i` with
    `r = n - i` moves remaining, after `r + 1` steps the tape is `Tape.moveLeft`
    iterated `r` times on the input. -/
theorem moveLeftFixedTimes_tape_remaining (n : Nat) :
    ∀ (r i : Nat) (_ : i + r = n) (t : Tape),
      (steps (moveLeftFixedTimes n)
          ⟨MachineState.running ⟨i, by omega⟩, t⟩ (r + 1)).tape
        = tapeMoveLeftN r t := by
  intro r
  induction r with
  | zero =>
      intro i h_eq t
      have h_i : i = n := by omega
      have h_state_eq : (⟨MachineState.running ⟨i, by omega⟩, t⟩ : Config (n + 1))
            = ⟨MachineState.running ⟨n, by omega⟩, t⟩ := by
        congr 1; congr 1; apply Fin.ext; exact h_i
      show (steps (moveLeftFixedTimes n)
              ⟨MachineState.running ⟨i, by omega⟩, t⟩ 1).tape = _
      rw [h_state_eq]
      show (step (moveLeftFixedTimes n)
              ⟨MachineState.running ⟨n, by omega⟩, t⟩).tape = _
      rw [step_moveLeftFixedTimes_halt n t]; rfl
  | succ k ih =>
      intro i h_eq t
      have h_lt : i < n := by omega
      show (steps (moveLeftFixedTimes n)
              ⟨MachineState.running ⟨i, by omega⟩, t⟩ (k + 1 + 1)).tape = _
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, steps_add]
      show (steps (moveLeftFixedTimes n)
              (step (moveLeftFixedTimes n)
                ⟨MachineState.running ⟨i, by omega⟩, t⟩) (k + 1)).tape = _
      rw [step_moveLeftFixedTimes_advance n i h_lt t, ih (i + 1) (by omega) t.moveLeft]
      rfl

/-- **Tape post-condition for `moveLeftFixedTimes n`** (initial state form):
    after `n + 1` steps the head has moved `n` cells left, the tape being
    `Tape.moveLeft` iterated `n` times. Reusable tape companion of
    `moveLeftFixedTimes_accepts`, needed by the shuttle's return navigation
    (`13_remote_read_design.md §10i`). -/
theorem moveLeftFixedTimes_tape (n : Nat) (t : Tape) :
    (steps (moveLeftFixedTimes n)
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ (n + 1)).tape
      = tapeMoveLeftN n t :=
  moveLeftFixedTimes_tape_remaining n n 0 (by omega) t

/-- `tapeMoveLeftN` peels its last application: `(k+1)`-fold = `k`-fold then one. -/
theorem tapeMoveLeftN_succ_left (k : Nat) (t : Tape) :
    tapeMoveLeftN (k + 1) t = (tapeMoveLeftN k t).moveLeft := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => show tapeMoveLeftN (k + 1) t.moveLeft = _; rw [ih t.moveLeft]; rfl

/-- **Full config after `i ≤ n` steps of `moveLeftFixedTimes n`:** running at
    state `i`, tape moved `i` cells left. Mirror of `moveRightFixedTimes_config_at`;
    supplies the running-throughout witness for the `RunBounded` leaf. -/
theorem moveLeftFixedTimes_config_at (n : Nat) :
    ∀ (i : Nat) (_ : i ≤ n) (t : Tape),
      steps (moveLeftFixedTimes n) ⟨MachineState.running ⟨0, by omega⟩, t⟩ i
        = ⟨MachineState.running ⟨i, by omega⟩, tapeMoveLeftN i t⟩ := by
  intro i
  induction i with
  | zero => intro _ t; rfl
  | succ k ih =>
      intro hk t
      rw [steps_succ, ih (by omega) t,
          step_moveLeftFixedTimes_advance n k (by omega) (tapeMoveLeftN k t),
          ← tapeMoveLeftN_succ_left k t]

-- ============================================================================
-- Section 23: Mirror composites — consumeAndWalkLeftToNonblank,
-- writeSentinelBeforeX
-- ============================================================================

/-- **`consumeAndWalkLeftToNonblank`**: mirror of
    `consumeAndWalkRightToNonblank`. Writes blank at the current
    position, walks left past blanks, halts at first non-blank. -/
def consumeAndWalkLeftToNonblank : TM (1 + 1) :=
  seq (writeAndHalt Symbol.blank Direction.stay) walkLeftToNonblank

/-- **`writeSentinelBeforeX`**: mirror of `writeSentinelAfterX`.
    Walks left past x to first blank (position -1, the original
    left-edge), advances left one more, writes a `one` sentinel.

    Caveat: for BitString inputs, walkLeftToBlank starts at x[0]
    (non-blank) and walks left immediately to the blank at position
    -1. So this composite places the sentinel at position -2. -/
def writeSentinelBeforeX : TM (1 + (2 + 1)) :=
  seq walkLeftToBlank
    (seq (moveLeftFixedTimes 1) (writeAndHalt Symbol.one Direction.stay))

-- ============================================================================
-- Section 24: copyAdjacentBitLeft (mirror of copyAdjacentBit)
-- ============================================================================

/-- **`copyAdjacentBitLeft`**: mirror of `copyAdjacentBit`. Reads the
    head's symbol, moves left, writes that same symbol at the
    new position.

    Used by counter-prepender for the symmetric "copy left"
    operation. -/
def copyAdjacentBitLeft : TM 4 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      match r with
      | Symbol.zero =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := Symbol.zero
            move  := Direction.left }
      | Symbol.one =>
          { nextState := MachineState.running ⟨2, by omega⟩
            write := Symbol.one
            move  := Direction.left }
      | Symbol.blank =>
          { nextState := MachineState.running ⟨3, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | Symbol.mark =>
          { nextState := MachineState.running ⟨3, by omega⟩
            write := Symbol.mark
            move  := Direction.left }
    else if q.val = 1 then
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.zero
        move  := Direction.stay }
    else if q.val = 2 then
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.one
        move  := Direction.stay }
    else
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.blank
        move  := Direction.stay }

/-- copyAdjacentBitLeft state 0 on zero: preserve, move left, go state 1. -/
theorem step_copyAdjacentBitLeft_state0_zero (t : Tape) (h : t.head = Symbol.zero) :
    step copyAdjacentBitLeft
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBitLeft.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.zero from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.zero) Direction.left } : Config 4) = _
  have h_write : t.write Symbol.zero = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- copyAdjacentBitLeft state 0 on one: preserve, move left, go state 2. -/
theorem step_copyAdjacentBitLeft_state0_one (t : Tape) (h : t.head = Symbol.one) :
    step copyAdjacentBitLeft
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨2, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBitLeft.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.one from h]
  show ({ state := MachineState.running ⟨2, by omega⟩
          tape := applyMove (t.write Symbol.one) Direction.left } : Config 4) = _
  have h_write : t.write Symbol.one = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- copyAdjacentBitLeft state 1: write zero, halt. -/
theorem step_copyAdjacentBitLeft_state1 (t : Tape) :
    step copyAdjacentBitLeft
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.zero } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBitLeft.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rfl

/-- copyAdjacentBitLeft state 2: write one, halt. -/
theorem step_copyAdjacentBitLeft_state2 (t : Tape) :
    step copyAdjacentBitLeft
        { state := MachineState.running ⟨2, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.one } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBitLeft.transition ⟨2, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rfl

/-- copyAdjacentBitLeft halts in 2 steps for zero-headed input. -/
theorem copyAdjacentBitLeft_accepts_zero (t : Tape) (h : t.head = Symbol.zero) :
    (steps copyAdjacentBitLeft
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ 2).state =
      MachineState.halted HaltState.accept := by
  show (step copyAdjacentBitLeft
          (step copyAdjacentBitLeft
            ⟨MachineState.running ⟨0, by omega⟩, t⟩)).state =
        MachineState.halted HaltState.accept
  rw [step_copyAdjacentBitLeft_state0_zero t h]
  exact congrArg Config.state (step_copyAdjacentBitLeft_state1 t.moveLeft)

/-- copyAdjacentBitLeft halts in 2 steps for one-headed input. -/
theorem copyAdjacentBitLeft_accepts_one (t : Tape) (h : t.head = Symbol.one) :
    (steps copyAdjacentBitLeft
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ 2).state =
      MachineState.halted HaltState.accept := by
  show (step copyAdjacentBitLeft
          (step copyAdjacentBitLeft
            ⟨MachineState.running ⟨0, by omega⟩, t⟩)).state =
        MachineState.halted HaltState.accept
  rw [step_copyAdjacentBitLeft_state0_one t h]
  exact congrArg Config.state (step_copyAdjacentBitLeft_state2 t.moveLeft)

/-- copyAdjacentBitLeft state 0 on blank: preserve, move left, go state 3. -/
theorem step_copyAdjacentBitLeft_state0_blank (t : Tape) (h : t.head = Symbol.blank) :
    step copyAdjacentBitLeft
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨3, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBitLeft.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨3, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 4) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- copyAdjacentBitLeft state 3: write blank, halt. -/
theorem step_copyAdjacentBitLeft_state3 (t : Tape) :
    step copyAdjacentBitLeft
        { state := MachineState.running ⟨3, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.blank } := by
  unfold step
  simp only
  show (let tr := copyAdjacentBitLeft.transition ⟨3, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rfl

/-- **copyAdjacentBitLeft halts in 2 steps on a blank-headed tape**. -/
theorem copyAdjacentBitLeft_accepts_blank (t : Tape) (h : t.head = Symbol.blank) :
    (steps copyAdjacentBitLeft
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ 2).state =
      MachineState.halted HaltState.accept := by
  show (step copyAdjacentBitLeft
          (step copyAdjacentBitLeft
            ⟨MachineState.running ⟨0, by omega⟩, t⟩)).state =
        MachineState.halted HaltState.accept
  rw [step_copyAdjacentBitLeft_state0_blank t h]
  exact congrArg Config.state (step_copyAdjacentBitLeft_state3 t.moveLeft)

-- ============================================================================
-- Section 25: negateBit gadget
-- ============================================================================

/-- **`negateBit`**: a 1-state TM that reads the current bit and
    writes its negation: zero → one, one → zero. Blank stays blank.
    Halts after 1 step. -/
def negateBit : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    match r with
    | Symbol.zero =>
        { nextState := MachineState.halted HaltState.accept
          write := Symbol.one
          move  := Direction.stay }
    | Symbol.one =>
        { nextState := MachineState.halted HaltState.accept
          write := Symbol.zero
          move  := Direction.stay }
    | Symbol.blank =>
        { nextState := MachineState.halted HaltState.accept
          write := Symbol.blank
          move  := Direction.stay }
    | Symbol.mark =>
        { nextState := MachineState.halted HaltState.accept
          write := Symbol.mark
          move  := Direction.stay }

/-- negateBit on zero: writes one, halts. -/
theorem step_negateBit_zero (t : Tape) (h : t.head = Symbol.zero) :
    step negateBit
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.one } := by
  unfold step
  simp only
  show (let tr := negateBit.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.zero from h]
  rfl

/-- negateBit on one: writes zero, halts. -/
theorem step_negateBit_one (t : Tape) (h : t.head = Symbol.one) :
    step negateBit
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.zero } := by
  unfold step
  simp only
  show (let tr := negateBit.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.one from h]
  rfl

-- ============================================================================
-- Section 26: 1-step move primitives
-- ============================================================================

/-- **`moveRightOnce`**: a 1-state TM that preserves the head's
    symbol, moves right once, then halt-accepts. -/
def moveRightOnce : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    { nextState := MachineState.halted HaltState.accept
      write := r
      move  := Direction.right }

/-- **`moveLeftOnce`**: mirror — preserves head, moves left, halts. -/
def moveLeftOnce : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    { nextState := MachineState.halted HaltState.accept
      write := r
      move  := Direction.left }

/-- moveRightOnce single-step: preserve, move right, halt. -/
theorem step_moveRightOnce (t : Tape) :
    step moveRightOnce
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := moveRightOnce.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write t.read) Direction.right } : Config 1) = _
  have h_write : t.write t.read = t := Tape.write_read t
  rw [h_write]; rfl

/-- moveLeftOnce single-step: preserve, move left, halt. -/
theorem step_moveLeftOnce (t : Tape) :
    step moveLeftOnce
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := moveLeftOnce.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write t.read) Direction.left } : Config 1) = _
  have h_write : t.write t.read = t := Tape.write_read t
  rw [h_write]; rfl

-- ============================================================================
-- Section 27: writeListRight — write a fixed symbol list rightward
-- ============================================================================

/-- **`writeListRight bs`**: an `(bs.length + 1)`-state TM that on
    any input writes the symbol list `bs` to the tape (starting at
    the current head position), moving right after each write, then
    halt-accepts.

    State `i ∈ {0, ..., bs.length - 1}`: write `bs[i]`, move right,
    go to state `i + 1`. State `bs.length`: halt-accept (preserve).

    Step count: `bs.length + 1`. -/
def writeListRight (bs : List Symbol) : TM (bs.length + 1) where
  start := ⟨0, by omega⟩
  transition := fun q _ =>
    if h_final : q.val = bs.length then
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.blank
        move  := Direction.stay }
    else
      have h_lt : q.val < bs.length := by
        have h := q.isLt
        omega
      have h_next : q.val + 1 < bs.length + 1 := by omega
      { nextState := MachineState.running ⟨q.val + 1, h_next⟩
        write := bs[q.val]'h_lt
        move  := Direction.right }

/-- **`writeListLeft bs`**: mirror — writes symbol list moving left
    after each write. State i writes bs[i], moves left, goes to
    state i+1. State bs.length halts. -/
def writeListLeft (bs : List Symbol) : TM (bs.length + 1) where
  start := ⟨0, by omega⟩
  transition := fun q _ =>
    if h_final : q.val = bs.length then
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.blank
        move  := Direction.stay }
    else
      have h_lt : q.val < bs.length := by
        have h := q.isLt
        omega
      have h_next : q.val + 1 < bs.length + 1 := by omega
      { nextState := MachineState.running ⟨q.val + 1, h_next⟩
        write := bs[q.val]'h_lt
        move  := Direction.left }

-- ============================================================================
-- Section 28: walkToStartOfX / walkToEndOfX composites
-- ============================================================================

/-- **`walkToStartOfX`**: walk left until reading the blank before
    x's start, then move right one to land at x[0].

    From any head position in x (or at the left edge of x), after
    this gadget the head is at x[0].

    Implemented as: `seq walkLeftToBlank moveRightOnce`. -/
def walkToStartOfX : TM (1 + 1) :=
  seq walkLeftToBlank moveRightOnce

/-- **`walkToEndOfX`**: walk right past x until reading the trailing
    blank. Halts at position |x| (the first blank past x).

    Implemented as: just `walkRightToBlank`. (Alias for clarity.) -/
def walkToEndOfX : TM 1 := walkRightToBlank

/-- **`walkToEndOfX` halts on every BitString**: from initConfig,
    after `x.length + 1` steps, halts at position |x|.

    Direct consequence of `walkRightToBlank_acceptsAt_bitstring`. -/
theorem walkToEndOfX_accepts (x : BitString) :
    (steps walkToEndOfX (initConfig walkToEndOfX x) (x.length + 1)).state =
      MachineState.halted HaltState.accept :=
  walkRightToBlank_acceptsAt_bitstring x

-- ============================================================================
-- Section 29: writeListRight / writeListLeft multi-step accept proofs
-- ============================================================================

/-- `writeListRight bs` single-step at state i < bs.length: writes
    bs[i], moves right, goes to state i+1. -/
theorem step_writeListRight_advance (bs : List Symbol) (i : Nat)
    (h_lt : i < bs.length) (t : Tape) :
    step (writeListRight bs)
        { state := MachineState.running ⟨i, by omega⟩, tape := t } =
      { state := MachineState.running ⟨i + 1, by omega⟩
        tape := (t.write (bs[i]'h_lt)).moveRight } := by
  unfold step
  simp only
  show (let tr := (writeListRight bs).transition ⟨i, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (bs.length + 1))) = _
  have h_ne : i ≠ bs.length := Nat.ne_of_lt h_lt
  show (let tr : Transition (bs.length + 1) :=
          (if _ : i = bs.length then
              { nextState := MachineState.halted HaltState.accept
                write := Symbol.blank
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨i + 1, by omega⟩
                write := bs[i]'h_lt
                move := Direction.right })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (bs.length + 1))) = _
  rw [dif_neg h_ne]
  rfl

/-- `writeListRight bs` single-step at state bs.length (final): writes
    blank, stays, halt-accepts. -/
theorem step_writeListRight_halt (bs : List Symbol) (t : Tape) :
    step (writeListRight bs)
        { state := MachineState.running ⟨bs.length, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.blank } := by
  unfold step
  simp only
  show (let tr := (writeListRight bs).transition ⟨bs.length, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (bs.length + 1))) = _
  show (let tr : Transition (bs.length + 1) :=
          (if _ : bs.length = bs.length then
              { nextState := MachineState.halted HaltState.accept
                write := Symbol.blank
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨bs.length + 1, by omega⟩
                write := bs[bs.length]'(by omega)
                move := Direction.right })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (bs.length + 1))) = _
  rw [dif_pos rfl]
  rfl

/-- **Multi-step accept for writeListRight (parameterized by remaining
    steps).** If from state `i` we have exactly `r + 1` remaining steps
    to halt (with `i + r = bs.length`), then after `r + 1` steps the TM
    halt-accepts. -/
theorem writeListRight_accepts_remaining (bs : List Symbol) :
    ∀ (r : Nat) (i : Nat) (_h_eq : i + r = bs.length) (t : Tape),
      (steps (writeListRight bs)
          { state := MachineState.running ⟨i, by omega⟩, tape := t }
          (r + 1)).state = MachineState.halted HaltState.accept := by
  intro r
  induction r with
  | zero =>
      intro i h_eq t
      have h_i : i = bs.length := by omega
      have h_state_eq :
          (⟨MachineState.running ⟨i, by omega⟩, t⟩ : Config (bs.length+1)) =
          (⟨MachineState.running ⟨bs.length, by omega⟩, t⟩ : Config (bs.length+1)) := by
        congr 1
        congr 1
        apply Fin.ext
        exact h_i
      show (steps (writeListRight bs)
              { state := MachineState.running ⟨i, by omega⟩, tape := t } 1).state =
            MachineState.halted HaltState.accept
      rw [h_state_eq]
      show (step (writeListRight bs)
              { state := MachineState.running ⟨bs.length, by omega⟩, tape := t }).state =
            MachineState.halted HaltState.accept
      rw [step_writeListRight_halt bs t]
  | succ k ih =>
      intro i h_eq t
      have h_lt : i < bs.length := by omega
      have h_step1 := step_writeListRight_advance bs i h_lt t
      have h_eq_next : (i + 1) + k = bs.length := by omega
      have h_ih := ih (i + 1) h_eq_next (t.write (bs[i]'h_lt)).moveRight
      show (steps (writeListRight bs)
              { state := MachineState.running ⟨i, by omega⟩, tape := t }
              (k + 1 + 1)).state = MachineState.halted HaltState.accept
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, steps_add]
      show (steps (writeListRight bs)
              (step (writeListRight bs)
                ⟨MachineState.running ⟨i, by omega⟩, t⟩)
              (k + 1)).state = _
      rw [h_step1]
      exact h_ih

/-- **Initial-config form:** `writeListRight bs` halts on every input
    in `bs.length + 1` steps. -/
theorem writeListRight_accepts (bs : List Symbol) (x : BitString) :
    (steps (writeListRight bs) (initConfig (writeListRight bs) x)
        (bs.length + 1)).state = MachineState.halted HaltState.accept := by
  show (steps (writeListRight bs)
          { state := MachineState.running ⟨0, by omega⟩, tape := initTape x }
          (bs.length + 1)).state = MachineState.halted HaltState.accept
  exact writeListRight_accepts_remaining bs bs.length 0 (by omega) (initTape x)

/-- `writeListLeft bs` single-step at state i < bs.length: writes
    bs[i], moves left, goes to state i+1. -/
theorem step_writeListLeft_advance (bs : List Symbol) (i : Nat)
    (h_lt : i < bs.length) (t : Tape) :
    step (writeListLeft bs)
        { state := MachineState.running ⟨i, by omega⟩, tape := t } =
      { state := MachineState.running ⟨i + 1, by omega⟩
        tape := (t.write (bs[i]'h_lt)).moveLeft } := by
  unfold step
  simp only
  show (let tr := (writeListLeft bs).transition ⟨i, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (bs.length + 1))) = _
  have h_ne : i ≠ bs.length := Nat.ne_of_lt h_lt
  show (let tr : Transition (bs.length + 1) :=
          (if _ : i = bs.length then
              { nextState := MachineState.halted HaltState.accept
                write := Symbol.blank
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨i + 1, by omega⟩
                write := bs[i]'h_lt
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (bs.length + 1))) = _
  rw [dif_neg h_ne]
  rfl

/-- `writeListLeft bs` single-step at state bs.length (final): writes
    blank, stays, halt-accepts. -/
theorem step_writeListLeft_halt (bs : List Symbol) (t : Tape) :
    step (writeListLeft bs)
        { state := MachineState.running ⟨bs.length, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.blank } := by
  unfold step
  simp only
  show (let tr := (writeListLeft bs).transition ⟨bs.length, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (bs.length + 1))) = _
  show (let tr : Transition (bs.length + 1) :=
          (if _ : bs.length = bs.length then
              { nextState := MachineState.halted HaltState.accept
                write := Symbol.blank
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨bs.length + 1, by omega⟩
                write := bs[bs.length]'(by omega)
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (bs.length + 1))) = _
  rw [dif_pos rfl]
  rfl

/-- **Multi-step accept for writeListLeft (parameterized by remaining
    steps).** -/
theorem writeListLeft_accepts_remaining (bs : List Symbol) :
    ∀ (r : Nat) (i : Nat) (_h_eq : i + r = bs.length) (t : Tape),
      (steps (writeListLeft bs)
          { state := MachineState.running ⟨i, by omega⟩, tape := t }
          (r + 1)).state = MachineState.halted HaltState.accept := by
  intro r
  induction r with
  | zero =>
      intro i h_eq t
      have h_i : i = bs.length := by omega
      have h_state_eq :
          (⟨MachineState.running ⟨i, by omega⟩, t⟩ : Config (bs.length+1)) =
          (⟨MachineState.running ⟨bs.length, by omega⟩, t⟩ : Config (bs.length+1)) := by
        congr 1
        congr 1
        apply Fin.ext
        exact h_i
      show (steps (writeListLeft bs)
              { state := MachineState.running ⟨i, by omega⟩, tape := t } 1).state =
            MachineState.halted HaltState.accept
      rw [h_state_eq]
      show (step (writeListLeft bs)
              { state := MachineState.running ⟨bs.length, by omega⟩, tape := t }).state =
            MachineState.halted HaltState.accept
      rw [step_writeListLeft_halt bs t]
  | succ k ih =>
      intro i h_eq t
      have h_lt : i < bs.length := by omega
      have h_step1 := step_writeListLeft_advance bs i h_lt t
      have h_eq_next : (i + 1) + k = bs.length := by omega
      have h_ih := ih (i + 1) h_eq_next (t.write (bs[i]'h_lt)).moveLeft
      show (steps (writeListLeft bs)
              { state := MachineState.running ⟨i, by omega⟩, tape := t }
              (k + 1 + 1)).state = MachineState.halted HaltState.accept
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, steps_add]
      show (steps (writeListLeft bs)
              (step (writeListLeft bs)
                ⟨MachineState.running ⟨i, by omega⟩, t⟩)
              (k + 1)).state = _
      rw [h_step1]
      exact h_ih

/-- **Initial-config form:** `writeListLeft bs` halts on every input
    in `bs.length + 1` steps. -/
theorem writeListLeft_accepts (bs : List Symbol) (x : BitString) :
    (steps (writeListLeft bs) (initConfig (writeListLeft bs) x)
        (bs.length + 1)).state = MachineState.halted HaltState.accept := by
  show (steps (writeListLeft bs)
          { state := MachineState.running ⟨0, by omega⟩, tape := initTape x }
          (bs.length + 1)).state = MachineState.halted HaltState.accept
  exact writeListLeft_accepts_remaining bs bs.length 0 (by omega) (initTape x)

-- ============================================================================
-- Section 30: walkLeftToBlank on a BitString initConfig (non-empty)
-- ============================================================================

/-- **`walkLeftToBlank` accept on a non-empty BitString from
    initConfig**: halt-accepts in exactly 2 steps. The initConfig has
    `left = []` and `head = bitToSymbol b` (non-blank), so by
    `walkLeftToBlank_acceptsAt` with `left = []` we get
    `0 + 2 = 2` steps. -/
theorem walkLeftToBlank_acceptsAt_bitstring_nonempty
    (b : PNP.Strings.Bit) (rest : BitString) :
    (steps walkLeftToBlank (initConfig walkLeftToBlank (b :: rest)) 2).state =
      MachineState.halted HaltState.accept := by
  show (steps walkLeftToBlank
          { state := MachineState.running walkLeftToBlank.start
            tape := initTape (b :: rest) } 2).state =
        MachineState.halted HaltState.accept
  show (steps walkLeftToBlank
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨[], bitToSymbol b, rest.map bitToSymbol⟩⟩ 2).state =
        MachineState.halted HaltState.accept
  have h : (steps walkLeftToBlank
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨[], bitToSymbol b, rest.map bitToSymbol⟩⟩
              ([].length + 2)).state =
              MachineState.halted HaltState.accept :=
    walkLeftToBlank_acceptsAt [] (bitToSymbol_ne_blank b)
      (fun _ hs => by cases hs)
  exact h

-- ============================================================================
-- Section 31: walkToStartOfX composite accept
-- ============================================================================

/-- **`walkToStartOfX` accept on a non-empty BitString**: from
    initConfig, halt-accepts in exactly 3 steps. Composition:
    walkLeftToBlank (2 steps from b :: rest) hits the leftmost blank,
    then moveRightOnce (1 step) advances to land at the original head
    position b. -/
theorem walkToStartOfX_accepts_nonempty
    (b : PNP.Strings.Bit) (rest : BitString) :
    acceptsIn walkToStartOfX (b :: rest) 3 := by
  show acceptsIn (seq walkLeftToBlank moveRightOnce) (b :: rest) 3
  show acceptsIn (seq walkLeftToBlank moveRightOnce) (b :: rest) (1 + 1 + 1)
  refine seq_acceptsIn_of_chain
    walkLeftToBlank
    moveRightOnce
    (b :: rest) 1 ?_ ?_ 1 ?_
  · -- h_run : ∀ i ≤ 1, ∃ q, (steps walkLeftToBlank initConfig i).state = running q.
    intro i hi
    -- i ∈ {0, 1}.
    rcases Nat.lt_or_ge i 1 with hi0 | hi1
    · have h_i : i = 0 := by omega
      subst h_i
      exact ⟨⟨0, by omega⟩, rfl⟩
    · have h_i : i = 1 := by omega
      subst h_i
      refine ⟨⟨0, by omega⟩, ?_⟩
      -- After 1 step of walkLeftToBlank from initConfig (b :: rest):
      -- head = bitToSymbol b (non-blank), so step moves left, stays at state 0.
      show (step walkLeftToBlank
              (initConfig walkLeftToBlank (b :: rest))).state =
            MachineState.running ⟨0, by omega⟩
      show (step walkLeftToBlank
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨[], bitToSymbol b, rest.map bitToSymbol⟩⟩).state =
            MachineState.running ⟨0, by omega⟩
      have h_head : (⟨[], bitToSymbol b, rest.map bitToSymbol⟩ : Tape).head ≠ Symbol.blank :=
        bitToSymbol_ne_blank b
      rw [step_walkLeftToBlank_nonblank
            ⟨[], bitToSymbol b, rest.map bitToSymbol⟩ h_head]
  · -- h_acc_next : (steps walkLeftToBlank initConfig 2).state = halted accept.
    show (steps walkLeftToBlank
            (initConfig walkLeftToBlank (b :: rest)) 2).state =
          MachineState.halted HaltState.accept
    exact walkLeftToBlank_acceptsAt_bitstring_nonempty b rest
  · -- h_M₂_acc : moveRightOnce halts in 1 step from the chained config.
    refine ⟨1, Nat.le_refl _, ?_⟩
    -- Need (steps moveRightOnce ⟨running 0, post-tape⟩ 1).state = halted accept.
    show (step moveRightOnce
            ⟨MachineState.running moveRightOnce.start,
              (steps walkLeftToBlank
                (initConfig walkLeftToBlank (b :: rest)) 2).tape⟩).state =
          MachineState.halted HaltState.accept
    show (step moveRightOnce
            ⟨MachineState.running ⟨0, by omega⟩,
              (steps walkLeftToBlank
                (initConfig walkLeftToBlank (b :: rest)) 2).tape⟩).state =
          MachineState.halted HaltState.accept
    rw [step_moveRightOnce]

-- ============================================================================
-- Section 32: initConfig accept wrappers for 1-step primitives
-- ============================================================================

/-- **`moveRightOnce` accepts every input in 1 step.** Direct
    consequence of `step_moveRightOnce` applied at the initial tape. -/
theorem moveRightOnce_accepts (x : BitString) :
    (steps moveRightOnce (initConfig moveRightOnce x) 1).state =
      MachineState.halted HaltState.accept := by
  show (step moveRightOnce (initConfig moveRightOnce x)).state =
        MachineState.halted HaltState.accept
  show (step moveRightOnce
          { state := MachineState.running ⟨0, by omega⟩
            tape := initTape x }).state =
        MachineState.halted HaltState.accept
  rw [step_moveRightOnce]

/-- **`moveLeftOnce` accepts every input in 1 step.** -/
theorem moveLeftOnce_accepts (x : BitString) :
    (steps moveLeftOnce (initConfig moveLeftOnce x) 1).state =
      MachineState.halted HaltState.accept := by
  show (step moveLeftOnce (initConfig moveLeftOnce x)).state =
        MachineState.halted HaltState.accept
  show (step moveLeftOnce
          { state := MachineState.running ⟨0, by omega⟩
            tape := initTape x }).state =
        MachineState.halted HaltState.accept
  rw [step_moveLeftOnce]

/-- **`negateBit` halt-accepts in 1 step on every input** (regardless
    of head symbol — zero, one, or blank all halt). -/
theorem negateBit_accepts (x : BitString) :
    (steps negateBit (initConfig negateBit x) 1).state =
      MachineState.halted HaltState.accept := by
  show (step negateBit (initConfig negateBit x)).state =
        MachineState.halted HaltState.accept
  show (step negateBit
          { state := MachineState.running ⟨0, by omega⟩
            tape := initTape x }).state =
        MachineState.halted HaltState.accept
  unfold step
  simp only
  show (let tr := negateBit.transition ⟨0, by omega⟩ (initTape x).read
        ({ state := tr.nextState
           tape := applyMove ((initTape x).write tr.write) tr.move } : Config 1)).state =
        MachineState.halted HaltState.accept
  cases h_read : (initTape x).read with
  | zero => rfl
  | one => rfl
  | blank => rfl
  | mark => rfl

-- ============================================================================
-- Section 33: writeAfterX — 2-stage seq composite with full accept proof
-- ============================================================================

/-- **`writeAfterX s`**: walks right past x to the first trailing blank,
    then writes symbol `s` at that position and halts.

    Implementation: `seq walkRightToBlank (writeAndHalt s stay)`.

    Step count: `x.length + 2` (the walk takes `x.length + 1` steps to
    locate the trailing blank, then the write takes 1 step). -/
def writeAfterX (s : Symbol) : TM (1 + 1) :=
  seq walkRightToBlank (writeAndHalt s Direction.stay)

/-- **`writeAfterX s` accept proof from initConfig on any BitString**:
    halt-accepts in exactly `x.length + 2` steps.

    This is the first seq composite multi-step accept proof to use the
    full `walkRightToBlank_running_at` machinery to discharge the
    `h_run` hypothesis of `seq_acceptsIn_of_chain`. The pattern here
    generalizes to all "walk-and-then-do-something" composites. -/
theorem writeAfterX_accepts (s : Symbol) (x : BitString) :
    acceptsIn (writeAfterX s) x (x.length + 2) := by
  show acceptsIn (seq walkRightToBlank (writeAndHalt s Direction.stay))
        x (x.length + 2)
  show acceptsIn (seq walkRightToBlank (writeAndHalt s Direction.stay))
        x (x.length + 1 + 1)
  refine seq_acceptsIn_of_chain
    walkRightToBlank
    (writeAndHalt s Direction.stay)
    x x.length ?_ ?_ 1 ?_
  · -- h_run: ∀ i ≤ x.length, ∃ q, (steps walkRightToBlank initConfig i).state = running q.
    intro i hi
    refine ⟨⟨0, by omega⟩, ?_⟩
    -- Need to derive from walkRightToBlank_running_at.
    cases x with
    | nil =>
        -- x = []. i ≤ 0 means i = 0.
        have h_len_nil : ([] : BitString).length = 0 := rfl
        rw [h_len_nil] at hi
        have h_i : i = 0 := Nat.eq_zero_of_le_zero hi
        subst h_i
        rfl
    | cons b xs =>
        -- initTape (b :: xs) = ⟨[], bitToSymbol b, xs.map bitToSymbol⟩.
        -- (b :: xs).length = xs.length + 1, so i ≤ xs.length + 1.
        have h_len_cons : (b :: xs).length = xs.length + 1 := by simp
        rw [h_len_cons] at hi
        show (steps walkRightToBlank
                { state := MachineState.running walkRightToBlank.start
                  tape := initTape (b :: xs) } i).state =
              MachineState.running ⟨0, by omega⟩
        show (steps walkRightToBlank
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨[], bitToSymbol b, xs.map bitToSymbol⟩⟩ i).state =
              MachineState.running ⟨0, by omega⟩
        have h_xs_len : (xs.map bitToSymbol).length = xs.length := by
          simp [List.length_map]
        have h_le_right : i ≤ (xs.map bitToSymbol).length + 1 := by
          rw [h_xs_len]; omega
        exact walkRightToBlank_running_at i
          [] (xs.map bitToSymbol) (bitToSymbol b)
          (bitToSymbol_ne_blank b)
          (map_bitToSymbol_no_blank xs)
          h_le_right
  · -- h_acc_next: (steps walkRightToBlank initConfig (x.length + 1)).state = halted accept.
    exact walkRightToBlank_acceptsAt_bitstring x
  · -- h_M₂_acc: writeAndHalt accepts in 1 step from the chained config.
    refine ⟨1, Nat.le_refl _, ?_⟩
    show (step (writeAndHalt s Direction.stay)
            ⟨MachineState.running (writeAndHalt s Direction.stay).start,
              (steps walkRightToBlank
                (initConfig walkRightToBlank x) (x.length + 1)).tape⟩).state =
          MachineState.halted HaltState.accept
    show (step (writeAndHalt s Direction.stay)
            ⟨MachineState.running ⟨0, by omega⟩,
              (steps walkRightToBlank
                (initConfig walkRightToBlank x) (x.length + 1)).tape⟩).state =
          MachineState.halted HaltState.accept
    rw [step_writeAndHalt]

/-- **`writeBeforeX s`**: walks left to the first blank (position -1 of
    a non-empty BitString input from initConfig), then writes symbol
    `s` and halts.

    Implementation: `seq walkLeftToBlank (writeAndHalt s stay)`.

    Step count on non-empty input: 3 (2 for the walk + 1 for the
    write). On empty input: 2 (walk halts immediately on blank head). -/
def writeBeforeX (s : Symbol) : TM (1 + 1) :=
  seq walkLeftToBlank (writeAndHalt s Direction.stay)

/-- **`writeBeforeX s` accept proof for non-empty BitString**:
    halt-accepts in exactly 3 steps. -/
theorem writeBeforeX_accepts_nonempty
    (s : Symbol) (b : PNP.Strings.Bit) (rest : BitString) :
    acceptsIn (writeBeforeX s) (b :: rest) 3 := by
  show acceptsIn (seq walkLeftToBlank (writeAndHalt s Direction.stay))
        (b :: rest) 3
  show acceptsIn (seq walkLeftToBlank (writeAndHalt s Direction.stay))
        (b :: rest) (1 + 1 + 1)
  refine seq_acceptsIn_of_chain
    walkLeftToBlank
    (writeAndHalt s Direction.stay)
    (b :: rest) 1 ?_ ?_ 1 ?_
  · -- h_run: ∀ i ≤ 1, running 0.
    intro i hi
    refine ⟨⟨0, by omega⟩, ?_⟩
    -- Use walkLeftToBlank_running_at with left = [], head = bitToSymbol b.
    show (steps walkLeftToBlank
            { state := MachineState.running walkLeftToBlank.start
              tape := initTape (b :: rest) } i).state =
          MachineState.running ⟨0, by omega⟩
    show (steps walkLeftToBlank
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨[], bitToSymbol b, rest.map bitToSymbol⟩⟩ i).state =
          MachineState.running ⟨0, by omega⟩
    exact walkLeftToBlank_running_at i
      [] (rest.map bitToSymbol) (bitToSymbol b)
      (bitToSymbol_ne_blank b)
      (fun _ hs => by cases hs)
      (by simp; omega)
  · -- h_acc_next: walkLeftToBlank halts at step 2.
    exact walkLeftToBlank_acceptsAt_bitstring_nonempty b rest
  · -- h_M₂_acc: writeAndHalt in 1 step.
    refine ⟨1, Nat.le_refl _, ?_⟩
    show (step (writeAndHalt s Direction.stay)
            ⟨MachineState.running ⟨0, by omega⟩,
              (steps walkLeftToBlank
                (initConfig walkLeftToBlank (b :: rest)) 2).tape⟩).state =
          MachineState.halted HaltState.accept
    rw [step_writeAndHalt]

-- ============================================================================
-- Section 35: BitString-form running invariants for walkRight/LeftToBlank
-- ============================================================================

/-- **`walkRightToBlank` running invariant (BitString form)**: from
    `initConfig walkRightToBlank x`, after `i ≤ x.length` steps the
    machine is still running at state 0.

    This is the convenient wrapper around `walkRightToBlank_running_at`
    for `seq_acceptsIn_of_chain` calls when M₁ = walkRightToBlank. -/
theorem walkRightToBlank_running_at_initConfig
    (x : BitString) (i : Nat) (h_le : i ≤ x.length) :
    (steps walkRightToBlank (initConfig walkRightToBlank x) i).state =
      MachineState.running ⟨0, by omega⟩ := by
  cases x with
  | nil =>
      have h_i : i = 0 := by
        have h_len_nil : ([] : BitString).length = 0 := rfl
        rw [h_len_nil] at h_le
        exact Nat.eq_zero_of_le_zero h_le
      subst h_i
      rfl
  | cons b xs =>
      have h_len_cons : (b :: xs).length = xs.length + 1 := by simp
      rw [h_len_cons] at h_le
      show (steps walkRightToBlank
              { state := MachineState.running walkRightToBlank.start
                tape := initTape (b :: xs) } i).state =
            MachineState.running ⟨0, by omega⟩
      show (steps walkRightToBlank
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨[], bitToSymbol b, xs.map bitToSymbol⟩⟩ i).state =
            MachineState.running ⟨0, by omega⟩
      have h_xs_len : (xs.map bitToSymbol).length = xs.length := by
        simp [List.length_map]
      have h_le_right : i ≤ (xs.map bitToSymbol).length + 1 := by
        rw [h_xs_len]; omega
      exact walkRightToBlank_running_at i
        [] (xs.map bitToSymbol) (bitToSymbol b)
        (bitToSymbol_ne_blank b)
        (map_bitToSymbol_no_blank xs)
        h_le_right

/-- **`walkLeftToBlank` running invariant (BitString form, non-empty)**:
    from `initConfig walkLeftToBlank (b :: rest)`, after `i ≤ 1` steps
    the machine is still running at state 0. (For empty input, the
    head is blank and the machine halts at step 1, so no running
    interval beyond step 0.) -/
theorem walkLeftToBlank_running_at_initConfig_nonempty
    (b : PNP.Strings.Bit) (rest : BitString) (i : Nat) (h_le : i ≤ 1) :
    (steps walkLeftToBlank
        (initConfig walkLeftToBlank (b :: rest)) i).state =
      MachineState.running ⟨0, by omega⟩ := by
  show (steps walkLeftToBlank
          { state := MachineState.running walkLeftToBlank.start
            tape := initTape (b :: rest) } i).state =
        MachineState.running ⟨0, by omega⟩
  show (steps walkLeftToBlank
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨[], bitToSymbol b, rest.map bitToSymbol⟩⟩ i).state =
        MachineState.running ⟨0, by omega⟩
  exact walkLeftToBlank_running_at i
    [] (rest.map bitToSymbol) (bitToSymbol b)
    (bitToSymbol_ne_blank b)
    (fun _ hs => by cases hs)
    (by simp; omega)

-- ============================================================================
-- Section 36: prependKZeros multi-step accept for K ≥ 1
-- ============================================================================

/-- prependKZeros single-step at state 0 (with K ≥ 1): preserve head,
    move left, go to state 1. -/
theorem step_prependKZeros_init (K : Nat) (h_K : 0 < K) (t : Tape) :
    step (prependKZeros K)
        { state := MachineState.running ⟨0, Nat.zero_lt_succ K⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := (prependKZeros K).transition ⟨0, Nat.zero_lt_succ K⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  have h_K_ne : (0 : Nat) ≠ K := Nat.ne_of_lt h_K
  show (let tr : Transition (K + 1) :=
          (if _ : (0 : Nat) = K then
              { nextState := MachineState.halted HaltState.accept
                write := if K = 0 then t.read else Symbol.zero
                move := Direction.stay }
            else if _ : (0 : Nat) = 0 then
              { nextState := MachineState.running ⟨1, by omega⟩
                write := t.read
                move := Direction.left }
            else
              { nextState := MachineState.running ⟨1, by omega⟩
                write := Symbol.zero
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  rw [dif_neg h_K_ne, dif_pos rfl]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write t.read) Direction.left } : Config (K + 1)) = _
  have h_write : t.write t.read = t := Tape.write_read t
  rw [h_write]; rfl

/-- prependKZeros single-step at state i (with 1 ≤ i < K): write zero,
    move left, go to state i+1. -/
theorem step_prependKZeros_advance (K i : Nat)
    (h_init : 0 < i) (h_lt : i < K) (t : Tape) :
    step (prependKZeros K)
        { state := MachineState.running ⟨i, by omega⟩, tape := t } =
      { state := MachineState.running ⟨i + 1, by omega⟩
        tape := (t.write Symbol.zero).moveLeft } := by
  unfold step
  simp only
  show (let tr := (prependKZeros K).transition ⟨i, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  have h_ne_K : i ≠ K := Nat.ne_of_lt h_lt
  have h_ne_0 : i ≠ 0 := Nat.pos_iff_ne_zero.mp h_init
  show (let tr : Transition (K + 1) :=
          (if _ : i = K then
              { nextState := MachineState.halted HaltState.accept
                write := if K = 0 then t.read else Symbol.zero
                move := Direction.stay }
            else if _ : i = 0 then
              { nextState := MachineState.running ⟨1, by omega⟩
                write := t.read
                move := Direction.left }
            else
              { nextState := MachineState.running ⟨i + 1, by omega⟩
                write := Symbol.zero
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  rw [dif_neg h_ne_K, dif_neg h_ne_0]
  rfl

/-- prependKZeros single-step at state K (final, with K ≥ 1): write
    zero, stay, halt-accept. -/
theorem step_prependKZeros_halt (K : Nat) (h_K : 0 < K) (t : Tape) :
    step (prependKZeros K)
        { state := MachineState.running ⟨K, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.zero } := by
  unfold step
  simp only
  show (let tr := (prependKZeros K).transition ⟨K, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  have h_K_ne_zero : K ≠ 0 := Nat.pos_iff_ne_zero.mp h_K
  show (let tr : Transition (K + 1) :=
          (if _ : K = K then
              { nextState := MachineState.halted HaltState.accept
                write := if K = 0 then t.read else Symbol.zero
                move := Direction.stay }
            else if _ : K = 0 then
              { nextState := MachineState.running ⟨1, by omega⟩
                write := t.read
                move := Direction.left }
            else
              { nextState := MachineState.running ⟨K + 1, by omega⟩
                write := Symbol.zero
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  rw [dif_pos rfl, if_neg h_K_ne_zero]
  rfl

/-- **Multi-step accept for prependKZeros at states 1..K (advance
    phase).** From state `i` with `1 ≤ i ≤ K` and `K ≥ 1`, after
    exactly `K - i + 1` steps the machine halt-accepts.

    Parameterized on `r = K - i` (remaining advance steps) for clean
    induction. -/
theorem prependKZeros_accepts_from_advance (K : Nat) (h_K : 0 < K) :
    ∀ (r : Nat) (i : Nat) (_h_pos : 0 < i) (_h_eq : i + r = K) (t : Tape),
      (steps (prependKZeros K)
          { state := MachineState.running ⟨i, by omega⟩, tape := t }
          (r + 1)).state = MachineState.halted HaltState.accept := by
  intro r
  induction r with
  | zero =>
      intro i h_pos h_eq t
      have h_i : i = K := by omega
      have h_state_eq :
          (⟨MachineState.running ⟨i, by omega⟩, t⟩ : Config (K+1)) =
          (⟨MachineState.running ⟨K, by omega⟩, t⟩ : Config (K+1)) := by
        congr 1
        congr 1
        apply Fin.ext
        exact h_i
      show (steps (prependKZeros K)
              { state := MachineState.running ⟨i, by omega⟩, tape := t } 1).state =
            MachineState.halted HaltState.accept
      rw [h_state_eq]
      show (step (prependKZeros K)
              { state := MachineState.running ⟨K, by omega⟩, tape := t }).state =
            MachineState.halted HaltState.accept
      rw [step_prependKZeros_halt K h_K t]
  | succ k ih =>
      intro i h_pos h_eq t
      have h_lt : i < K := by omega
      have h_step1 := step_prependKZeros_advance K i h_pos h_lt t
      have h_eq_next : (i + 1) + k = K := by omega
      have h_ih := ih (i + 1) (by omega) h_eq_next
                       (t.write Symbol.zero).moveLeft
      show (steps (prependKZeros K)
              { state := MachineState.running ⟨i, by omega⟩, tape := t }
              (k + 1 + 1)).state = MachineState.halted HaltState.accept
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, steps_add]
      show (steps (prependKZeros K)
              (step (prependKZeros K)
                ⟨MachineState.running ⟨i, by omega⟩, t⟩)
              (k + 1)).state = _
      rw [h_step1]
      exact h_ih

/-- **Full accept for prependKZeros K with K ≥ 1**: from initConfig on
    any BitString, halt-accepts in exactly `K + 1` steps.

    Composition: step 1 uses `step_prependKZeros_init` (preserve head,
    moveLeft to state 1), then `K` more steps via the advance phase
    end with halt-accept at state K. -/
theorem prependKZeros_accepts_pos (K : Nat) (h_K : 0 < K) (x : BitString) :
    (steps (prependKZeros K) (initConfig (prependKZeros K) x)
        (K + 1)).state = MachineState.halted HaltState.accept := by
  -- Pattern-match on K to expose successor form (eliminates K - 1 noise).
  -- The challenge: K + 1 (step count) coincides with prependKZeros K's type
  -- size, so direct rw on K+1 hits the type. Use a congr-based equality
  -- between two specific steps invocations to circumvent the motive issue.
  match K, h_K with
  | K' + 1, _ =>
    -- The step count (K' + 1) + 1 ≠ 1 + (K' + 1) definitionally, but they
    -- are equal via Nat.add_comm. We convert via a manual equality lemma
    -- that only touches the step count argument.
    have h_steps_eq :
        (steps (prependKZeros (K' + 1))
            (initConfig (prependKZeros (K' + 1)) x)
            ((K' + 1) + 1)).state =
        (steps (prependKZeros (K' + 1))
            (initConfig (prependKZeros (K' + 1)) x)
            (1 + (K' + 1))).state := by
      congr 1
      congr 1
      omega
    rw [h_steps_eq]
    -- Now step count is 1 + (K' + 1), no conflict with the TM type.
    rw [steps_add]
    show (steps (prependKZeros (K' + 1))
            (step (prependKZeros (K' + 1))
              (initConfig (prependKZeros (K' + 1)) x))
            (K' + 1)).state = _
    show (steps (prependKZeros (K' + 1))
            (step (prependKZeros (K' + 1))
              ⟨MachineState.running ⟨0, Nat.zero_lt_succ (K' + 1)⟩, initTape x⟩)
            (K' + 1)).state = _
    rw [step_prependKZeros_init (K' + 1) (Nat.zero_lt_succ K') (initTape x)]
    -- After step 1: state 1, tape moved left.
    -- accepts_from_advance with i = 1, r = K' (so 1 + K' = K' + 1).
    exact prependKZeros_accepts_from_advance (K' + 1) (Nat.zero_lt_succ K')
      K' 1 (by omega) (by omega) (initTape x).moveLeft

-- ============================================================================
-- Section 37: counterPrepender — dynamic-K runtime gadget building blocks
-- ============================================================================

-- The dynamic-K counterPrepender (for SMN discharge) requires several
-- navigation sub-gadgets. The full algorithm is documented in
-- doc/plan/WTF/11_counterPrepender_dynamic_design.md. Below are the
-- foundational sub-gadgets, built bottom-up with accept proofs.

/-- **`seekToJStart`**: navigation gadget that walks right past x to
    the first trailing blank (the "delimiter"), then moves one cell
    right into the J counter region.

    Implementation: `seq walkRightToBlank moveRightOnce`.

    Step count from initConfig on any BitString: `x.length + 2`. -/
def seekToJStart : TM (1 + 1) :=
  seq walkRightToBlank moveRightOnce

/-- **`seekToJStart` accept proof from initConfig on any BitString**:
    halt-accepts in exactly `x.length + 2` steps. Mirror of
    writeAfterX_accepts but without the trailing write — pure
    navigation. -/
theorem seekToJStart_accepts (x : BitString) :
    acceptsIn seekToJStart x (x.length + 2) := by
  show acceptsIn (seq walkRightToBlank moveRightOnce) x (x.length + 2)
  show acceptsIn (seq walkRightToBlank moveRightOnce) x (x.length + 1 + 1)
  refine seq_acceptsIn_of_chain
    walkRightToBlank moveRightOnce
    x x.length ?_ ?_ 1 ?_
  · -- h_run: ∀ i ≤ x.length, running 0.
    intro i hi
    refine ⟨⟨0, by omega⟩, ?_⟩
    exact walkRightToBlank_running_at_initConfig x i hi
  · -- h_acc_next: walkRightToBlank halts at x.length + 1.
    exact walkRightToBlank_acceptsAt_bitstring x
  · -- h_M₂_acc: moveRightOnce in 1 step.
    refine ⟨1, Nat.le_refl _, ?_⟩
    show (step moveRightOnce
            ⟨MachineState.running moveRightOnce.start,
              (steps walkRightToBlank
                (initConfig walkRightToBlank x) (x.length + 1)).tape⟩).state =
          MachineState.halted HaltState.accept
    show (step moveRightOnce
            ⟨MachineState.running ⟨0, by omega⟩,
              (steps walkRightToBlank
                (initConfig walkRightToBlank x) (x.length + 1)).tape⟩).state =
          MachineState.halted HaltState.accept
    rw [step_moveRightOnce]

/-- **`writeDelimiterBlank`**: places a blank at the first trailing
    position past x. Since the cell past x is already blank by
    initTape's structure, this is a no-op write; the gadget's purpose
    is to navigate the head to that position (which it does via
    walkRightToBlank inside writeAfterX).

    Implementation: `writeAfterX Symbol.blank`. (Step count:
    x.length + 2.) -/
def writeDelimiterBlank : TM (1 + 1) :=
  writeAfterX Symbol.blank

/-- Accept proof for writeDelimiterBlank: identical to writeAfterX. -/
theorem writeDelimiterBlank_accepts (x : BitString) :
    acceptsIn writeDelimiterBlank x (x.length + 2) :=
  writeAfterX_accepts Symbol.blank x

/-- **`walkLeftPastJCounter`**: a 3-state TM intended to walk from a
    "past-J" blank position back through any J ones (J ≥ 0), through
    the delimiter blank, and halt at the last x cell.

    Transition logic:
    - State 0 (past-J region, expect blanks then a J one):
      - On blank: move left, stay 0 (skip past-J padding blanks).
      - On non-blank: move left, go state 1 (entering J counter ones,
        or directly into x if J was 0 and there's no padding).
    - State 1 (walking through J ones):
      - On non-blank (J one): move left, stay 1.
      - On blank (delimiter): move left, go state 2.
    - State 2 (at delimiter, last move to land on x):
      - On non-blank: halt-accept (we're at last x bit).
      - On blank: move left, stay 2 (shouldn't occur with valid
        invariant but defined for totality).

    This gadget is the inverse navigation of seekToJStart for the
    J ≥ 1 case (where state 0's "non-blank → state 1" path fires).

    See doc/plan/WTF/11_counterPrepender_dynamic_design.md for the
    surrounding algorithm. -/
def walkLeftPastJCounter : TM 3 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨0, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | s =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := s
            move  := Direction.left }
    else if q.val = 1 then
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨2, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | s =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := s
            move  := Direction.left }
    else
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨2, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | s =>
          { nextState := MachineState.halted HaltState.accept
            write := s
            move  := Direction.stay }

/-- State 0 of walkLeftPastJCounter on blank: preserve, move left,
    stay 0. -/
theorem step_walkLeftPastJCounter_state0_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftPastJCounter
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftPastJCounter.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 3) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- State 0 of walkLeftPastJCounter on non-blank: preserve, move
    left, go state 1. -/
theorem step_walkLeftPastJCounter_state0_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkLeftPastJCounter
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftPastJCounter.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 3) = _
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftPastJCounter.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 3) = _
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftPastJCounter.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.mark from h_head]
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.left } : Config 3) = _
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
/-- State 1 of walkLeftPastJCounter on non-blank (J one): preserve,
    move left, stay 1. -/
theorem step_walkLeftPastJCounter_state1_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkLeftPastJCounter
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftPastJCounter.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.zero from h_head]
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 3) = _
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftPastJCounter.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.one from h_head]
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 3) = _
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftPastJCounter.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.mark from h_head]
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.left } : Config 3) = _
      rw [h_write]; rfl
/-- State 1 of walkLeftPastJCounter on blank (delimiter): preserve,
    move left, go state 2. -/
theorem step_walkLeftPastJCounter_state1_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftPastJCounter
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨2, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftPastJCounter.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨2, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 3) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- State 2 of walkLeftPastJCounter on non-blank (last x bit):
    halt-accept. -/
theorem step_walkLeftPastJCounter_state2_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkLeftPastJCounter
        { state := MachineState.running ⟨2, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftPastJCounter.transition ⟨2, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.zero from h_head]
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.zero) Direction.stay } : Config 3) = _
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftPastJCounter.transition ⟨2, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.one from h_head]
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.one) Direction.stay } : Config 3) = _
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftPastJCounter.transition ⟨2, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.mark from h_head]
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 3) = _
      rw [h_write]; rfl
/-- **walkLeftPastJCounter accept proof for J=1, non-empty x case**:
    from a tape ⟨[J_one, delimiter_blank, x_last_bit, ...], blank, []⟩
    where J_one is non-blank and x_last_bit is non-blank, the gadget
    halts in exactly 4 steps at x_last_bit.

    Step sequence (with `j` = the J one, `xb` = x's last bit):
    - Initial: state 0, head blank, left = [j, blank, xb, ...].
    - Step 1: state 0 + blank → moveLeft, stay 0. Head = j.
    - Step 2: state 0 + non-blank → moveLeft, state 1. Head = blank.
    - Step 3: state 1 + blank → moveLeft, state 2. Head = xb.
    - Step 4: state 2 + non-blank → halt-accept. -/
theorem walkLeftPastJCounter_acceptsAt_J1
    (j xb : Symbol) (rest : List Symbol) (right : List Symbol)
    (h_j_nb : j ≠ Symbol.blank) (h_xb_nb : xb ≠ Symbol.blank) :
    (steps walkLeftPastJCounter
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨[j, Symbol.blank, xb] ++ rest, Symbol.blank, right⟩⟩
        4).state = MachineState.halted HaltState.accept := by
  -- Expand 4 = 1 + 1 + 1 + 1 to peel off one step at a time.
  show (step walkLeftPastJCounter
          (step walkLeftPastJCounter
            (step walkLeftPastJCounter
              (step walkLeftPastJCounter
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨[j, Symbol.blank, xb] ++ rest, Symbol.blank, right⟩⟩)))).state =
        MachineState.halted HaltState.accept
  -- Step 1: state 0, head blank.
  rw [step_walkLeftPastJCounter_state0_blank
        ⟨[j, Symbol.blank, xb] ++ rest, Symbol.blank, right⟩ rfl]
  -- After moveLeft: left list becomes [Symbol.blank, xb] ++ rest, head = j.
  have h_ml1 :
      (⟨[j, Symbol.blank, xb] ++ rest, Symbol.blank, right⟩ : Tape).moveLeft =
        ⟨[Symbol.blank, xb] ++ rest, j, Symbol.blank :: right⟩ := by
    simp [Tape.moveLeft]
  rw [h_ml1]
  -- Step 2: state 0, head j (non-blank).
  rw [step_walkLeftPastJCounter_state0_nonblank
        ⟨[Symbol.blank, xb] ++ rest, j, Symbol.blank :: right⟩ h_j_nb]
  -- After moveLeft: left becomes [xb] ++ rest, head = blank.
  have h_ml2 :
      (⟨[Symbol.blank, xb] ++ rest, j, Symbol.blank :: right⟩ : Tape).moveLeft =
        ⟨[xb] ++ rest, Symbol.blank, j :: Symbol.blank :: right⟩ := by
    simp [Tape.moveLeft]
  rw [h_ml2]
  -- Step 3: state 1, head blank.
  rw [step_walkLeftPastJCounter_state1_blank
        ⟨[xb] ++ rest, Symbol.blank, j :: Symbol.blank :: right⟩ rfl]
  -- After moveLeft: left becomes rest, head = xb.
  have h_ml3 :
      (⟨[xb] ++ rest, Symbol.blank, j :: Symbol.blank :: right⟩ : Tape).moveLeft =
        ⟨rest, xb, Symbol.blank :: j :: Symbol.blank :: right⟩ := by
    simp [Tape.moveLeft]
  rw [h_ml3]
  -- Step 4: state 2, head xb (non-blank), halt-accept.
  exact congrArg Config.state
    (step_walkLeftPastJCounter_state2_nonblank
      ⟨rest, xb, Symbol.blank :: j :: Symbol.blank :: right⟩ h_xb_nb)

/-- **State 1 → halt from delimiter blank** (base case): starting from
    state 1 with head = blank (delimiter) and left = `[xb] ++ rest`
    (xb non-blank, the x-last-bit), after exactly 2 steps the gadget
    halt-accepts. -/
theorem walkLeftPastJCounter_state1_halt_from_delimiter
    (xb : Symbol) (h_xb_nb : xb ≠ Symbol.blank)
    (rest right : List Symbol) :
    (steps walkLeftPastJCounter
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨[xb] ++ rest, Symbol.blank, right⟩⟩
        2).state = MachineState.halted HaltState.accept := by
  show (step walkLeftPastJCounter
          (step walkLeftPastJCounter
            ⟨MachineState.running ⟨1, by omega⟩,
              ⟨[xb] ++ rest, Symbol.blank, right⟩⟩)).state =
        MachineState.halted HaltState.accept
  -- Step 1: state 1 + blank → state 2, moveLeft.
  rw [step_walkLeftPastJCounter_state1_blank
        ⟨[xb] ++ rest, Symbol.blank, right⟩ rfl]
  -- After moveLeft on ⟨[xb] ++ rest, blank, right⟩:
  --   left = rest, head = xb, right = blank :: right.
  have h_ml : (⟨[xb] ++ rest, Symbol.blank, right⟩ : Tape).moveLeft =
                ⟨rest, xb, Symbol.blank :: right⟩ := by
    simp [Tape.moveLeft]
  rw [h_ml]
  -- Step 2: state 2 + xb (non-blank) → halt.
  exact congrArg Config.state
    (step_walkLeftPastJCounter_state2_nonblank
      ⟨rest, xb, Symbol.blank :: right⟩ h_xb_nb)

/-- **State 1 → halt from non-blank head** (inductive lemma): starting
    from state 1 with head = curr_head (non-blank) and
    `left = J_to_consume ++ [delimiter, xb] ++ rest`, after exactly
    `J_to_consume.length + 3` steps the gadget halt-accepts.

    Inductive case: peel off one moveLeft (consuming curr_head in
    state 1), then either land at next J one and recurse, or land at
    delimiter and apply the base lemma. -/
theorem walkLeftPastJCounter_state1_halt_from_nonblank
    (J_to_consume : List Symbol)
    (h_J_nb : ∀ s ∈ J_to_consume, s ≠ Symbol.blank)
    (curr_head : Symbol) (h_curr_nb : curr_head ≠ Symbol.blank)
    (xb : Symbol) (h_xb_nb : xb ≠ Symbol.blank)
    (rest right : List Symbol) :
    (steps walkLeftPastJCounter
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨J_to_consume ++ [Symbol.blank, xb] ++ rest, curr_head, right⟩⟩
        (J_to_consume.length + 3)).state = MachineState.halted HaltState.accept := by
  induction J_to_consume generalizing curr_head right with
  | nil =>
      -- J_to_consume = []. 3 steps to halt.
      -- Step 1: state 1 + curr_head (non-blank) → state 1, moveLeft.
      -- After moveLeft on ⟨[blank, xb] ++ rest, curr_head, right⟩:
      --   left = [xb] ++ rest, head = blank, right = curr_head :: right.
      -- Then apply state1_halt_from_delimiter for 2 more steps.
      show (steps walkLeftPastJCounter
              ⟨MachineState.running ⟨1, by omega⟩,
                ⟨[] ++ [Symbol.blank, xb] ++ rest, curr_head, right⟩⟩
              3).state = _
      have h_simp : ([] : List Symbol) ++ [Symbol.blank, xb] ++ rest =
                      [Symbol.blank, xb] ++ rest := by simp
      rw [h_simp]
      -- Peel off step 1.
      show (steps walkLeftPastJCounter
              ⟨MachineState.running ⟨1, by omega⟩,
                ⟨[Symbol.blank, xb] ++ rest, curr_head, right⟩⟩
              (1 + 2)).state = _
      rw [steps_add]
      show (steps walkLeftPastJCounter
              (step walkLeftPastJCounter
                ⟨MachineState.running ⟨1, by omega⟩,
                  ⟨[Symbol.blank, xb] ++ rest, curr_head, right⟩⟩)
              2).state = _
      rw [step_walkLeftPastJCounter_state1_nonblank
            ⟨[Symbol.blank, xb] ++ rest, curr_head, right⟩ h_curr_nb]
      -- After moveLeft: ⟨[xb] ++ rest, blank, curr_head :: right⟩.
      have h_ml :
          (⟨[Symbol.blank, xb] ++ rest, curr_head, right⟩ : Tape).moveLeft =
            ⟨[xb] ++ rest, Symbol.blank, curr_head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_ml]
      exact walkLeftPastJCounter_state1_halt_from_delimiter
        xb h_xb_nb rest (curr_head :: right)
  | cons j_next j_rest ih =>
      -- J_to_consume = j_next :: j_rest. Peel off step 1.
      have h_j_next_nb : j_next ≠ Symbol.blank :=
        h_J_nb j_next (by simp)
      have h_j_rest_nb : ∀ s ∈ j_rest, s ≠ Symbol.blank :=
        fun s hs => h_J_nb s (by simp [hs])
      show (steps walkLeftPastJCounter
              ⟨MachineState.running ⟨1, by omega⟩,
                ⟨(j_next :: j_rest) ++ [Symbol.blank, xb] ++ rest,
                  curr_head, right⟩⟩
              (j_rest.length + 1 + 3)).state = _
      rw [show j_rest.length + 1 + 3 = 1 + (j_rest.length + 3) from by omega,
          steps_add]
      show (steps walkLeftPastJCounter
              (step walkLeftPastJCounter
                ⟨MachineState.running ⟨1, by omega⟩,
                  ⟨(j_next :: j_rest) ++ [Symbol.blank, xb] ++ rest,
                    curr_head, right⟩⟩)
              (j_rest.length + 3)).state = _
      rw [step_walkLeftPastJCounter_state1_nonblank
            ⟨(j_next :: j_rest) ++ [Symbol.blank, xb] ++ rest,
              curr_head, right⟩ h_curr_nb]
      -- After moveLeft: ⟨j_rest ++ [blank, xb] ++ rest, j_next, curr_head :: right⟩.
      have h_ml :
          (⟨(j_next :: j_rest) ++ [Symbol.blank, xb] ++ rest,
              curr_head, right⟩ : Tape).moveLeft =
            ⟨j_rest ++ [Symbol.blank, xb] ++ rest, j_next,
              curr_head :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_ml]
      exact ih h_j_rest_nb j_next h_j_next_nb (curr_head :: right)

/-- **walkLeftPastJCounter general accept lemma (J ≥ 1)**:
    from tape `⟨j_ones_rev ++ [delimiter, xb] ++ rest, blank, right⟩`
    (j_ones_rev non-empty, all non-blank; xb non-blank), the gadget
    halts in exactly `j_ones_rev.length + 3` steps at xb.

    Proof: peel off step 1 (state 0 + blank → state 0, head =
    j_first), peel off step 2 (state 0 + j_first → state 1, head =
    next), then apply state1 lemma. -/
theorem walkLeftPastJCounter_acceptsAt_general
    (j_ones_rev : List Symbol) (h_J_ne : j_ones_rev ≠ [])
    (h_J_nb : ∀ s ∈ j_ones_rev, s ≠ Symbol.blank)
    (xb : Symbol) (h_xb_nb : xb ≠ Symbol.blank)
    (rest right : List Symbol) :
    (steps walkLeftPastJCounter
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨j_ones_rev ++ [Symbol.blank, xb] ++ rest, Symbol.blank, right⟩⟩
        (j_ones_rev.length + 3)).state = MachineState.halted HaltState.accept := by
  cases j_ones_rev with
  | nil => exact absurd rfl h_J_ne
  | cons j_first j_rest =>
      have h_j_first_nb : j_first ≠ Symbol.blank :=
        h_J_nb j_first (by simp)
      have h_j_rest_nb : ∀ s ∈ j_rest, s ≠ Symbol.blank :=
        fun s hs => h_J_nb s (by simp [hs])
      -- (j_first :: j_rest).length + 3 = j_rest.length + 4
      --                                 = 1 + (j_rest.length + 3).
      -- Peel off step 1 (state 0 + blank past-J).
      show (steps walkLeftPastJCounter
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨(j_first :: j_rest) ++ [Symbol.blank, xb] ++ rest,
                  Symbol.blank, right⟩⟩
              (j_rest.length + 1 + 3)).state = _
      rw [show j_rest.length + 1 + 3 = 1 + (j_rest.length + 3) from by omega,
          steps_add]
      show (steps walkLeftPastJCounter
              (step walkLeftPastJCounter
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨(j_first :: j_rest) ++ [Symbol.blank, xb] ++ rest,
                    Symbol.blank, right⟩⟩)
              (j_rest.length + 3)).state = _
      rw [step_walkLeftPastJCounter_state0_blank
            ⟨(j_first :: j_rest) ++ [Symbol.blank, xb] ++ rest,
              Symbol.blank, right⟩ rfl]
      -- After step 1: ⟨j_rest ++ [blank, xb] ++ rest, j_first, blank :: right⟩.
      have h_ml1 :
          (⟨(j_first :: j_rest) ++ [Symbol.blank, xb] ++ rest,
              Symbol.blank, right⟩ : Tape).moveLeft =
            ⟨j_rest ++ [Symbol.blank, xb] ++ rest, j_first,
              Symbol.blank :: right⟩ := by
        simp [Tape.moveLeft]
      rw [h_ml1]
      -- j_rest.length + 3 = 1 + (j_rest.length + 2)... actually we apply state1
      -- lemma with J_to_consume = j_rest, but the lemma's count is
      -- (j_rest.length + 3) which already matches.
      -- The state1 lemma requires state 1 + non-blank head.
      -- But after step 1 we're at state 0, head j_first (non-blank).
      -- So we need to peel off step 2 (state 0 → state 1).
      rw [show j_rest.length + 3 = 1 + (j_rest.length + 2) from by omega,
          steps_add]
      show (steps walkLeftPastJCounter
              (step walkLeftPastJCounter
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨j_rest ++ [Symbol.blank, xb] ++ rest, j_first,
                    Symbol.blank :: right⟩⟩)
              (j_rest.length + 2)).state = _
      rw [step_walkLeftPastJCounter_state0_nonblank
            ⟨j_rest ++ [Symbol.blank, xb] ++ rest, j_first,
              Symbol.blank :: right⟩ h_j_first_nb]
      -- After step 2: ⟨moveLeft of above⟩.
      cases j_rest with
      | nil =>
          -- j_rest = []. After moveLeft on ⟨[blank, xb] ++ rest, j_first, blank :: right⟩:
          --   left = [xb] ++ rest, head = blank, right = j_first :: blank :: right.
          -- Remaining steps: 0 + 2 = 2. Apply state1_halt_from_delimiter.
          have h_simp : ([] : List Symbol) ++ [Symbol.blank, xb] ++ rest =
                          [Symbol.blank, xb] ++ rest := by simp
          rw [h_simp]
          have h_ml2 :
              (⟨[Symbol.blank, xb] ++ rest, j_first,
                  Symbol.blank :: right⟩ : Tape).moveLeft =
                ⟨[xb] ++ rest, Symbol.blank,
                  j_first :: Symbol.blank :: right⟩ := by
            simp [Tape.moveLeft]
          rw [h_ml2]
          have h_zero : ([] : List Symbol).length + 2 = 2 := by simp
          rw [h_zero]
          exact walkLeftPastJCounter_state1_halt_from_delimiter
            xb h_xb_nb rest (j_first :: Symbol.blank :: right)
      | cons j_second rest_J =>
          -- j_rest = j_second :: rest_J. After moveLeft:
          --   left = rest_J ++ [blank, xb] ++ rest, head = j_second.
          -- Apply state1_halt_from_nonblank with J_to_consume = rest_J,
          -- curr_head = j_second.
          have h_j_second_nb : j_second ≠ Symbol.blank :=
            h_j_rest_nb j_second (by simp)
          have h_rest_J_nb : ∀ s ∈ rest_J, s ≠ Symbol.blank :=
            fun s hs => h_j_rest_nb s (by simp [hs])
          have h_ml2 :
              (⟨(j_second :: rest_J) ++ [Symbol.blank, xb] ++ rest, j_first,
                  Symbol.blank :: right⟩ : Tape).moveLeft =
                ⟨rest_J ++ [Symbol.blank, xb] ++ rest, j_second,
                  j_first :: Symbol.blank :: right⟩ := by
            simp [Tape.moveLeft]
          rw [h_ml2]
          -- Need (j_second :: rest_J).length + 2 = rest_J.length + 3 steps.
          have h_len : (j_second :: rest_J).length + 2 = rest_J.length + 3 := by
            simp
          rw [h_len]
          exact walkLeftPastJCounter_state1_halt_from_nonblank
            rest_J h_rest_J_nb j_second h_j_second_nb xb h_xb_nb rest
            (j_first :: Symbol.blank :: right)

-- ============================================================================
-- Section 38: walkRightPastJCounter — mirror navigation gadget
-- ============================================================================

/-- **`walkRightPastJCounter`**: mirror of walkLeftPastJCounter. From a
    blank head (representing "we're at the delimiter blank between x's
    last bit and the J counter region"), walks right through any J ones
    (J ≥ 1) and halts at the past-J blank position.

    This is the navigation gadget used by the J-counter copy sub-gadget
    to transition from "at delimiter" to "at past-J position".

    State machine (3 states, mirror of walkLeftPastJCounter):
    - State 0 (at delim or right-of-x blank): blank → moveRight, stay 0
      (skip pre-J padding); non-blank → moveRight, go state 1 (entering
      J region).
    - State 1 (walking through J ones): non-blank → moveRight, stay 1;
      blank (past-J) → halt-accept.
    - State 2 (unreachable in valid usage; defined for totality): any →
      halt-accept. -/
def walkRightPastJCounter : TM 3 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨0, by omega⟩
            write := Symbol.blank
            move  := Direction.right }
      | s =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := s
            move  := Direction.right }
    else if q.val = 1 then
      match r with
      | Symbol.blank =>
          { nextState := MachineState.halted HaltState.accept
            write := Symbol.blank
            move  := Direction.stay }
      | s =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := s
            move  := Direction.right }
    else
      { nextState := MachineState.halted HaltState.accept
        write := r
        move  := Direction.stay }

/-- walkRightPastJCounter state 0 on blank: preserve, move right,
    stay 0. -/
theorem step_walkRightPastJCounter_state0_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkRightPastJCounter
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩
        tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := walkRightPastJCounter.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 3) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- walkRightPastJCounter state 0 on non-blank: preserve, move right,
    go state 1. -/
theorem step_walkRightPastJCounter_state0_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkRightPastJCounter
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩
        tape := t.moveRight } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkRightPastJCounter.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.zero from h_head]
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.right } : Config 3) = _
      rw [h_write]; rfl
  | one =>
      show (let tr := walkRightPastJCounter.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.one from h_head]
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.right } : Config 3) = _
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkRightPastJCounter.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.mark from h_head]
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.right } : Config 3) = _
      rw [h_write]; rfl
/-- walkRightPastJCounter state 1 on non-blank (J one): preserve, move
    right, stay 1. -/
theorem step_walkRightPastJCounter_state1_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkRightPastJCounter
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩
        tape := t.moveRight } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkRightPastJCounter.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.zero from h_head]
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.right } : Config 3) = _
      rw [h_write]; rfl
  | one =>
      show (let tr := walkRightPastJCounter.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.one from h_head]
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.right } : Config 3) = _
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkRightPastJCounter.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
      rw [show t.read = Symbol.mark from h_head]
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨1, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.right } : Config 3) = _
      rw [h_write]; rfl
/-- walkRightPastJCounter state 1 on blank (past-J): halt-accept. -/
theorem step_walkRightPastJCounter_state1_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkRightPastJCounter
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  show (let tr := walkRightPastJCounter.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 3)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write Symbol.blank) Direction.stay } : Config 3) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- **State 1 → halt from non-blank head** (inductive lemma for
    walkRightPastJCounter): from state 1 with head = curr_head
    (non-blank) and `right = remaining_J ++ [blank] ++ rest`, after
    exactly `remaining_J.length + 2` steps the gadget halt-accepts.

    Inductive case: peel off one moveRight (consuming curr_head in
    state 1), then either land at next J one and recurse, or land at
    past-J blank and halt. -/
theorem walkRightPastJCounter_state1_halt_from_nonblank
    (remaining_J : List Symbol)
    (h_J_nb : ∀ s ∈ remaining_J, s ≠ Symbol.blank)
    (curr_head : Symbol) (h_curr_nb : curr_head ≠ Symbol.blank)
    (left rest : List Symbol) :
    (steps walkRightPastJCounter
        ⟨MachineState.running ⟨1, by omega⟩,
          ⟨left, curr_head, remaining_J ++ [Symbol.blank] ++ rest⟩⟩
        (remaining_J.length + 2)).state = MachineState.halted HaltState.accept := by
  induction remaining_J generalizing curr_head left with
  | nil =>
      -- remaining_J = []. 2 steps to halt.
      -- Step 1: state 1 + curr_head (non-blank) → moveRight, stay 1.
      -- After moveRight on ⟨left, curr_head, [blank] ++ rest⟩:
      --   left = curr_head :: left, head = blank, right = rest.
      -- Step 2: state 1 + blank → halt.
      show (steps walkRightPastJCounter
              ⟨MachineState.running ⟨1, by omega⟩,
                ⟨left, curr_head, [] ++ [Symbol.blank] ++ rest⟩⟩
              2).state = _
      have h_simp : ([] : List Symbol) ++ [Symbol.blank] ++ rest =
                      Symbol.blank :: rest := by simp
      rw [h_simp]
      show (step walkRightPastJCounter
              (step walkRightPastJCounter
                ⟨MachineState.running ⟨1, by omega⟩,
                  ⟨left, curr_head, Symbol.blank :: rest⟩⟩)).state = _
      rw [step_walkRightPastJCounter_state1_nonblank
            ⟨left, curr_head, Symbol.blank :: rest⟩ h_curr_nb]
      -- After moveRight: ⟨curr_head :: left, blank, rest⟩.
      have h_mr : (⟨left, curr_head, Symbol.blank :: rest⟩ : Tape).moveRight =
                    ⟨curr_head :: left, Symbol.blank, rest⟩ := by
        simp [Tape.moveRight]
      rw [h_mr]
      exact congrArg Config.state
        (step_walkRightPastJCounter_state1_blank
          ⟨curr_head :: left, Symbol.blank, rest⟩ rfl)
  | cons j_next j_rest ih =>
      have h_j_next_nb : j_next ≠ Symbol.blank :=
        h_J_nb j_next (by simp)
      have h_j_rest_nb : ∀ s ∈ j_rest, s ≠ Symbol.blank :=
        fun s hs => h_J_nb s (by simp [hs])
      show (steps walkRightPastJCounter
              ⟨MachineState.running ⟨1, by omega⟩,
                ⟨left, curr_head, (j_next :: j_rest) ++ [Symbol.blank] ++ rest⟩⟩
              (j_rest.length + 1 + 2)).state = _
      rw [show j_rest.length + 1 + 2 = 1 + (j_rest.length + 2) from by omega,
          steps_add]
      show (steps walkRightPastJCounter
              (step walkRightPastJCounter
                ⟨MachineState.running ⟨1, by omega⟩,
                  ⟨left, curr_head, (j_next :: j_rest) ++ [Symbol.blank] ++ rest⟩⟩)
              (j_rest.length + 2)).state = _
      rw [step_walkRightPastJCounter_state1_nonblank
            ⟨left, curr_head, (j_next :: j_rest) ++ [Symbol.blank] ++ rest⟩ h_curr_nb]
      -- After moveRight: ⟨curr_head :: left, j_next, j_rest ++ [blank] ++ rest⟩.
      have h_mr :
          (⟨left, curr_head, (j_next :: j_rest) ++ [Symbol.blank] ++ rest⟩ : Tape).moveRight =
            ⟨curr_head :: left, j_next, j_rest ++ [Symbol.blank] ++ rest⟩ := by
        simp [Tape.moveRight]
      rw [h_mr]
      exact ih h_j_rest_nb j_next h_j_next_nb (curr_head :: left)

/-- **walkRightPastJCounter general accept lemma (J ≥ 1)**:
    from tape `⟨left, blank, j_ones ++ [past_J_blank] ++ rest⟩`
    (j_ones non-empty, all non-blank), the gadget halts in exactly
    `j_ones.length + 2` steps at the past-J blank.

    Proof: peel off step 1 (state 0 + blank → state 0, head =
    j_first), peel off step 2 (state 0 + j_first → state 1, head =
    j_rest.head or blank), then apply state 1 sub-lemma. -/
theorem walkRightPastJCounter_acceptsAt_general
    (j_ones : List Symbol) (h_J_ne : j_ones ≠ [])
    (h_J_nb : ∀ s ∈ j_ones, s ≠ Symbol.blank)
    (left rest : List Symbol) :
    (steps walkRightPastJCounter
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨left, Symbol.blank, j_ones ++ [Symbol.blank] ++ rest⟩⟩
        (j_ones.length + 2)).state = MachineState.halted HaltState.accept := by
  cases j_ones with
  | nil => exact absurd rfl h_J_ne
  | cons j_first j_rest =>
      have h_j_first_nb : j_first ≠ Symbol.blank :=
        h_J_nb j_first (by simp)
      have h_j_rest_nb : ∀ s ∈ j_rest, s ≠ Symbol.blank :=
        fun s hs => h_J_nb s (by simp [hs])
      -- (j_first :: j_rest).length + 2 = j_rest.length + 3 = 1 + (j_rest.length + 2).
      show (steps walkRightPastJCounter
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨left, Symbol.blank,
                  (j_first :: j_rest) ++ [Symbol.blank] ++ rest⟩⟩
              (j_rest.length + 1 + 2)).state = _
      rw [show j_rest.length + 1 + 2 = 1 + (j_rest.length + 2) from by omega,
          steps_add]
      show (steps walkRightPastJCounter
              (step walkRightPastJCounter
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨left, Symbol.blank,
                    (j_first :: j_rest) ++ [Symbol.blank] ++ rest⟩⟩)
              (j_rest.length + 2)).state = _
      rw [step_walkRightPastJCounter_state0_blank
            ⟨left, Symbol.blank,
              (j_first :: j_rest) ++ [Symbol.blank] ++ rest⟩ rfl]
      -- After step 1: ⟨blank :: left, j_first, j_rest ++ [blank] ++ rest⟩.
      have h_mr1 :
          (⟨left, Symbol.blank,
              (j_first :: j_rest) ++ [Symbol.blank] ++ rest⟩ : Tape).moveRight =
            ⟨Symbol.blank :: left, j_first,
              j_rest ++ [Symbol.blank] ++ rest⟩ := by
        simp [Tape.moveRight]
      rw [h_mr1]
      -- Peel off step 2: state 0 + j_first (non-blank) → moveRight, state 1.
      rw [show j_rest.length + 2 = 1 + (j_rest.length + 1) from by omega,
          steps_add]
      show (steps walkRightPastJCounter
              (step walkRightPastJCounter
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨Symbol.blank :: left, j_first,
                    j_rest ++ [Symbol.blank] ++ rest⟩⟩)
              (j_rest.length + 1)).state = _
      rw [step_walkRightPastJCounter_state0_nonblank
            ⟨Symbol.blank :: left, j_first,
              j_rest ++ [Symbol.blank] ++ rest⟩ h_j_first_nb]
      -- After step 2: depends on j_rest.
      cases j_rest with
      | nil =>
          -- j_rest = []. After moveRight on ⟨blank :: left, j_first, [blank] ++ rest⟩:
          --   left = j_first :: blank :: left, head = blank, right = rest.
          -- Remaining steps: 0 + 1 = 1. State 1 + blank → halt.
          have h_simp : ([] : List Symbol) ++ [Symbol.blank] ++ rest =
                          Symbol.blank :: rest := by simp
          rw [h_simp]
          have h_mr2 :
              (⟨Symbol.blank :: left, j_first, Symbol.blank :: rest⟩ : Tape).moveRight =
                ⟨j_first :: Symbol.blank :: left, Symbol.blank, rest⟩ := by
            simp [Tape.moveRight]
          rw [h_mr2]
          have h_zero : ([] : List Symbol).length + 1 = 1 := by simp
          rw [h_zero]
          exact congrArg Config.state
            (step_walkRightPastJCounter_state1_blank
              ⟨j_first :: Symbol.blank :: left, Symbol.blank, rest⟩ rfl)
      | cons j_second rest_J =>
          -- j_rest = j_second :: rest_J. After moveRight:
          --   left = j_first :: blank :: left, head = j_second.
          have h_j_second_nb : j_second ≠ Symbol.blank :=
            h_j_rest_nb j_second (by simp)
          have h_rest_J_nb : ∀ s ∈ rest_J, s ≠ Symbol.blank :=
            fun s hs => h_j_rest_nb s (by simp [hs])
          have h_mr2 :
              (⟨Symbol.blank :: left, j_first,
                  (j_second :: rest_J) ++ [Symbol.blank] ++ rest⟩ : Tape).moveRight =
                ⟨j_first :: Symbol.blank :: left, j_second,
                  rest_J ++ [Symbol.blank] ++ rest⟩ := by
            simp [Tape.moveRight]
          rw [h_mr2]
          have h_len : (j_second :: rest_J).length + 1 = rest_J.length + 2 := by simp
          rw [h_len]
          exact walkRightPastJCounter_state1_halt_from_nonblank
            rest_J h_rest_J_nb j_second h_j_second_nb
            (j_first :: Symbol.blank :: left) rest

-- ============================================================================
-- Section 39: walkLeftThroughBlockEncodedScratch
--
-- Path 3 (research-synthesis): the canonical 3-symbol pattern requires
-- 2-cell block encoding with parity-based position recovery. This
-- gadget walks left from past-block-encoded-scratch (head=blank) back
-- through scratch (bit, separator-blank pairs), detects the past-scratch
-- region via DOUBLE-BLANK pattern (separator + delim/consumed), then
-- halts at the next non-blank (= next remaining x bit OR x boundary).
--
-- 4 states + state-tracked look-behind.
-- ============================================================================

/-- **`walkLeftThroughBlockEncodedScratch`**: a 4-state TM that walks
    left through a block-encoded scratch region (bit + separator-blank
    pairs), detecting the past-scratch boundary by the unique
    "blank-blank" pattern (separator followed by delim/consumed) and
    halting at the first non-blank past it.

    **KNOWN OBSTACLE** (see doc/plan/WTF/14_block_encoding_obstacle.md):
    the "2 consecutive blanks" pattern this gadget detects is NOT
    actually unique to the past-scratch boundary. With scratch encoded
    as `[bit, sep_blank, bit, sep_blank, ...]`, the past-scratch
    blank + sep_k = 2 consecutive blanks INSIDE the scratch region.
    The gadget therefore halts incorrectly at the rightmost scratch
    bit rather than at the next x bit past scratch.

    This is a fundamental 3-symbol obstacle, not a gadget bug. The
    single-step lemmas below are still true (they describe the TM's
    actual one-step transitions), but the intended multi-step semantics
    cannot hold with 3 symbols and arbitrary x bit content. Retained
    here as a documented failure case for the research-synthesis
    block-encoding approach.

    State semantics:
    - State 0 (entry, head = past-scratch blank): blank → moveLeft,
      state 1 (we've crossed the first blank).
    - State 1 (last symbol was blank, look-behind context):
      - non-blank: just crossed into a bit cell (last blank was a
        separator). moveLeft, state 2.
      - blank: SECOND consecutive blank → we're past the scratch.
        moveLeft, state 3.
    - State 2 (last was bit, expecting separator-blank):
      - blank: standard separator. moveLeft, state 1.
      - non-blank: malformed input (separator missing). Treat as
        defensive halt — defined for totality.
    - State 3 (past scratch, walking through delim/consumed-x):
      - blank: moveLeft, stay 3.
      - non-blank: hit next remaining x bit (or x boundary).
        halt-accept (head stays). -/
def walkLeftThroughBlockEncodedScratch : TM 4 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      -- State 0: entry, expect blank.
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | s =>
          -- Defensive: non-blank at entry is unexpected; halt-reject.
          { nextState := MachineState.halted HaltState.reject
            write := s
            move  := Direction.stay }
    else if q.val = 1 then
      -- State 1: last was blank.
      match r with
      | Symbol.blank =>
          -- Two blanks in a row → past scratch.
          { nextState := MachineState.running ⟨3, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | s =>
          -- Non-blank just past a blank → bit cell, last blank was separator.
          { nextState := MachineState.running ⟨2, by omega⟩
            write := s
            move  := Direction.left }
    else if q.val = 2 then
      -- State 2: last was bit, expect separator-blank.
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | s =>
          -- Malformed: two bits in a row (should be bit, separator-blank).
          -- Halt-reject for defensive totality.
          { nextState := MachineState.halted HaltState.reject
            write := s
            move  := Direction.stay }
    else
      -- State 3: past scratch.
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨3, by omega⟩
            write := Symbol.blank
            move  := Direction.left }
      | s =>
          { nextState := MachineState.halted HaltState.accept
            write := s
            move  := Direction.stay }

/-- walkLeftThroughBlockEncodedScratch state 0 on blank: moveLeft, state 1. -/
theorem step_walkLeftThroughBlockEncodedScratch_state0_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftThroughBlockEncodedScratch
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 4) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- walkLeftThroughBlockEncodedScratch state 1 on blank: SECOND blank,
    transition to state 3 (past scratch). -/
theorem step_walkLeftThroughBlockEncodedScratch_state1_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftThroughBlockEncodedScratch
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨3, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨3, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 4) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- walkLeftThroughBlockEncodedScratch state 1 on non-blank: cross bit
    cell, transition to state 2. -/
theorem step_walkLeftThroughBlockEncodedScratch_state1_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkLeftThroughBlockEncodedScratch
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨2, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.zero from h_head]
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨2, by omega⟩
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 4) = _
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.one from h_head]
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨2, by omega⟩
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 4) = _
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨1, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.mark from h_head]
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.running ⟨2, by omega⟩
              tape := applyMove (t.write Symbol.mark) Direction.left } : Config 4) = _
      rw [h_write]; rfl
/-- walkLeftThroughBlockEncodedScratch state 2 on blank (separator):
    moveLeft, state 1. -/
theorem step_walkLeftThroughBlockEncodedScratch_state2_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftThroughBlockEncodedScratch
        { state := MachineState.running ⟨2, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨2, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 4) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- walkLeftThroughBlockEncodedScratch state 3 on blank: moveLeft, stay 3. -/
theorem step_walkLeftThroughBlockEncodedScratch_state3_blank (t : Tape)
    (h : t.head = Symbol.blank) :
    step walkLeftThroughBlockEncodedScratch
        { state := MachineState.running ⟨3, by omega⟩, tape := t } =
      { state := MachineState.running ⟨3, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨3, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨3, by omega⟩
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 4) = _
  have h_write : t.write Symbol.blank = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- walkLeftThroughBlockEncodedScratch state 3 on non-blank: halt-accept. -/
theorem step_walkLeftThroughBlockEncodedScratch_state3_nonblank (t : Tape)
    (h : t.head ≠ Symbol.blank) :
    step walkLeftThroughBlockEncodedScratch
        { state := MachineState.running ⟨3, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  cases h_head : t.head with
  | blank => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨3, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.zero from h_head]
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.zero) Direction.stay } : Config 4) = _
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨3, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.one from h_head]
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.one) Direction.stay } : Config 4) = _
      rw [h_write]; rfl
  | mark =>
      show (let tr := walkLeftThroughBlockEncodedScratch.transition ⟨3, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 4)) = _
      rw [show t.read = Symbol.mark from h_head]
      have h_write : t.write Symbol.mark = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 4) = _
      rw [h_write]; rfl

-- ============================================================================
-- Section 40: Phase 1 sub-gadgets (mark-based, WTF Wave 2 final design)
--
-- These gadgets compose into counterPrepender Phase 1: process x bit
-- by bit, marking each consumed cell with Symbol.mark, depositing the
-- bit value plus a mark-separator on right scratch.
-- ============================================================================

/-- **`markCurrentAndSeekDelim`**: marks the current cell with
    `Symbol.mark`, moves right, then walks right past any non-blank
    cells (= remaining x bits) until reaching the first blank
    (= delim past x).

    Implementation: `seq (writeAndHalt Symbol.mark Direction.right)
                         walkRightToBlank`.

    Step count from a config with head at x[i] (non-blank): exactly
    `1 + (|remaining_x| + 1)` = `|remaining_x| + 2` steps:
      - 1 step: write mark, moveRight.
      - 1 + |remaining_x| steps: walk through (|x|-i-1) cells + halt
        at first blank.

    After: cell at original position is Symbol.mark, head is at first
    blank past x. Saved scratch (if any) is preserved. -/
def markCurrentAndSeekDelim : TM (1 + 1) :=
  seq (writeAndHalt Symbol.mark Direction.right) walkRightToBlank

/-- Sanity check: `markCurrentAndSeekDelim` is well-defined and has
    the expected state count. -/
theorem markCurrentAndSeekDelim_states :
    @markCurrentAndSeekDelim.start.val = 0 := by rfl

/-- **`markCurrentAndSeekDelim` accept proof on a BitString from
    initConfig**: halt-accepts in `x.length + 1` steps for non-empty x.

    Step decomposition:
      - Step 1: writeAndHalt mark right. Marks x[0], head moves to x[1]
        (or to blank if |x|=1).
      - Steps 2..x.length+1: walkRightToBlank walks through x[1..|x|-1]
        (x.length - 1 cells) + halt step at trailing blank.

    Final tape state: position 0 = Symbol.mark, positions 1..|x|-1 = x's
    original bits, head at position |x| (trailing blank). -/
theorem markCurrentAndSeekDelim_accepts_nonempty
    (b : PNP.Strings.Bit) (rest : BitString) :
    acceptsIn markCurrentAndSeekDelim (b :: rest) ((b :: rest).length + 1) := by
  -- (b :: rest).length + 1 = rest.length + 2 = 1 + (rest.length + 1).
  show acceptsIn (seq (writeAndHalt Symbol.mark Direction.right) walkRightToBlank)
        (b :: rest) ((b :: rest).length + 1)
  have h_len : (b :: rest).length + 1 = 1 + (rest.length + 1) := by simp; omega
  rw [h_len]
  refine seq_acceptsIn_of_chain
    (writeAndHalt Symbol.mark Direction.right)
    walkRightToBlank
    (b :: rest) 0 ?_ ?_ (rest.length + 1) ?_
  · -- h_run: ∀ i ≤ 0, ∃ q, (steps M₁ initConfig i).state = running q.
    intro i hi
    have h_i : i = 0 := Nat.eq_zero_of_le_zero hi
    subst h_i
    exact ⟨⟨0, by omega⟩, rfl⟩
  · -- h_acc_next: writeAndHalt halts in 1 step.
    exact writeAndHalt_accepts Symbol.mark Direction.right (b :: rest)
  · -- h_M₂_acc: walkRightToBlank halts in (rest.length + 1) steps from chained tape.
    refine ⟨rest.length + 1, Nat.le_refl _, ?_⟩
    -- Compute the chained tape: after writeAndHalt mark right from initTape (b::rest).
    -- initTape (b::rest) = ⟨[], bitToSymbol b, rest.map bitToSymbol⟩.
    -- writeAndHalt writes mark at head, then moves right.
    -- After: ⟨[Symbol.mark], rest.head_or_blank, rest.tail_or_[]⟩.
    -- Specifically: if rest = [], we get ⟨[Symbol.mark], blank, []⟩;
    -- if rest = b' :: rest', we get ⟨[Symbol.mark], bitToSymbol b', rest'.map⟩.
    have h_chained_tape :
        (steps (writeAndHalt Symbol.mark Direction.right)
            (initConfig (writeAndHalt Symbol.mark Direction.right) (b :: rest)) 1).tape =
          ((initTape (b :: rest)).write Symbol.mark).moveRight := by
      show (step (writeAndHalt Symbol.mark Direction.right)
              (initConfig (writeAndHalt Symbol.mark Direction.right) (b :: rest))).tape =
            _
      show (step (writeAndHalt Symbol.mark Direction.right)
              ⟨MachineState.running ⟨0, by omega⟩, initTape (b :: rest)⟩).tape =
            _
      rw [step_writeAndHalt]
      rfl
    rw [h_chained_tape]
    -- initTape (b :: rest) = ⟨[], bitToSymbol b, rest.map bitToSymbol⟩.
    -- After write mark: ⟨[], Symbol.mark, rest.map bitToSymbol⟩.
    -- After moveRight: depends on rest.
    cases rest with
    | nil =>
        -- rest = []. After moveRight on ⟨[], mark, []⟩ = ⟨[mark], blank, []⟩.
        -- walkRightToBlank from this: head blank, halt in 1 step.
        -- rest.length + 1 = 1.
        have h_init : initTape ([b] : BitString) =
                      ⟨[], bitToSymbol b, []⟩ := rfl
        rw [h_init]
        have h_write : (⟨[], bitToSymbol b, []⟩ : Tape).write Symbol.mark =
                       ⟨[], Symbol.mark, []⟩ := by simp [Tape.write]
        rw [h_write]
        have h_mr : (⟨[], Symbol.mark, []⟩ : Tape).moveRight =
                    ⟨[Symbol.mark], Symbol.blank, []⟩ := by simp [Tape.moveRight]
        rw [h_mr]
        have h_zero : ([] : BitString).length + 1 = 1 := by simp
        rw [h_zero]
        show (step walkRightToBlank
                ⟨MachineState.running walkRightToBlank.start,
                  ⟨[Symbol.mark], Symbol.blank, []⟩⟩).state =
              MachineState.halted HaltState.accept
        exact congrArg Config.state
          (step_walkRightToBlank_blank ⟨[Symbol.mark], Symbol.blank, []⟩ rfl)
    | cons b' rest' =>
        -- rest = b' :: rest'. After moveRight: ⟨[mark], bitToSymbol b', rest'.map⟩.
        -- walkRightToBlank from this: head non-blank, walks through, halts.
        have h_init : initTape (b :: b' :: rest') =
                      ⟨[], bitToSymbol b, (b' :: rest').map bitToSymbol⟩ := rfl
        rw [h_init]
        have h_write :
            (⟨[], bitToSymbol b, (b' :: rest').map bitToSymbol⟩ : Tape).write Symbol.mark =
              ⟨[], Symbol.mark, (b' :: rest').map bitToSymbol⟩ := by simp [Tape.write]
        rw [h_write]
        have h_map : (b' :: rest').map bitToSymbol =
                     bitToSymbol b' :: rest'.map bitToSymbol := by simp
        rw [h_map]
        have h_mr :
            (⟨[], Symbol.mark, bitToSymbol b' :: rest'.map bitToSymbol⟩ : Tape).moveRight =
              ⟨[Symbol.mark], bitToSymbol b', rest'.map bitToSymbol⟩ := by
          simp [Tape.moveRight]
        rw [h_mr]
        -- Now walkRightToBlank from ⟨[mark], bitToSymbol b', rest'.map⟩ with non-blank head.
        -- The right list (rest'.map) has length rest'.length, all non-blank.
        -- walkRightToBlank_acceptsAt: halt in (rest'.length + 2) steps.
        -- (b' :: rest').length + 1 = rest'.length + 2. ✓
        have h_len : (b' :: rest').length + 1 = rest'.length + 2 := by simp
        rw [h_len]
        show (steps walkRightToBlank
                ⟨MachineState.running walkRightToBlank.start,
                  ⟨[Symbol.mark], bitToSymbol b', rest'.map bitToSymbol⟩⟩
                (rest'.length + 2)).state = _
        have h_rest_len : (rest'.map bitToSymbol).length = rest'.length := by
          simp [List.length_map]
        rw [← h_rest_len]
        exact walkRightToBlank_acceptsAt
          (rest'.map bitToSymbol)
          (bitToSymbol_ne_blank b')
          (map_bitToSymbol_no_blank rest')

-- ============================================================================
-- Section 41: Mark-skipping navigation primitives
-- ============================================================================

/-- **`walkRightSkippingMarks`**: a 1-state TM that walks right past
    Symbol.mark cells, halting on the first non-mark cell (zero, one,
    or blank). Used in Phase 1 to navigate past the marked region of
    consumed x cells.

    Transitions:
    - On Symbol.mark: preserve, moveRight, stay 0.
    - On Symbol.zero / Symbol.one / Symbol.blank: halt-accept (preserve,
      stay). -/
def walkRightSkippingMarks : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    match r with
    | Symbol.mark =>
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.mark
          move := Direction.right }
    | s =>
        { nextState := MachineState.halted HaltState.accept
          write := s
          move := Direction.stay }

/-- **`walkLeftSkippingMarks`**: mirror — walks left past Symbol.mark
    cells, halting on the first non-mark cell. -/
def walkLeftSkippingMarks : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r =>
    match r with
    | Symbol.mark =>
        { nextState := MachineState.running ⟨0, by omega⟩
          write := Symbol.mark
          move := Direction.left }
    | s =>
        { nextState := MachineState.halted HaltState.accept
          write := s
          move := Direction.stay }

/-- walkRightSkippingMarks single-step at mark: preserve, moveRight,
    stay 0. -/
theorem step_walkRightSkippingMarks_mark (t : Tape)
    (h : t.head = Symbol.mark) :
    step walkRightSkippingMarks
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩
        tape := t.moveRight } := by
  unfold step
  simp only
  show (let tr := walkRightSkippingMarks.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.mark) Direction.right } : Config 1) = _
  have h_write : t.write Symbol.mark = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- walkRightSkippingMarks single-step at non-mark: halt-accept. -/
theorem step_walkRightSkippingMarks_nonmark (t : Tape)
    (h : t.head ≠ Symbol.mark) :
    step walkRightSkippingMarks
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  cases h_head : t.head with
  | mark => exact absurd h_head h
  | zero =>
      show (let tr := walkRightSkippingMarks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.zero from h_head]
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.zero) Direction.stay } : Config 1) = _
      rw [h_write]; rfl
  | one =>
      show (let tr := walkRightSkippingMarks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.one from h_head]
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.one) Direction.stay } : Config 1) = _
      rw [h_write]; rfl
  | blank =>
      show (let tr := walkRightSkippingMarks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.blank from h_head]
      have h_write : t.write Symbol.blank = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.blank) Direction.stay } : Config 1) = _
      rw [h_write]; rfl

/-- walkLeftSkippingMarks single-step at mark: preserve, moveLeft, stay 0. -/
theorem step_walkLeftSkippingMarks_mark (t : Tape)
    (h : t.head = Symbol.mark) :
    step walkLeftSkippingMarks
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩
        tape := t.moveLeft } := by
  unfold step
  simp only
  show (let tr := walkLeftSkippingMarks.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.running ⟨0, by omega⟩
          tape := applyMove (t.write Symbol.mark) Direction.left } : Config 1) = _
  have h_write : t.write Symbol.mark = t := by
    rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- walkLeftSkippingMarks single-step at non-mark: halt-accept. -/
theorem step_walkLeftSkippingMarks_nonmark (t : Tape)
    (h : t.head ≠ Symbol.mark) :
    step walkLeftSkippingMarks
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  cases h_head : t.head with
  | mark => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftSkippingMarks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.zero from h_head]
      have h_write : t.write Symbol.zero = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.zero) Direction.stay } : Config 1) = _
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftSkippingMarks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.one from h_head]
      have h_write : t.write Symbol.one = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.one) Direction.stay } : Config 1) = _
      rw [h_write]; rfl
  | blank =>
      show (let tr := walkLeftSkippingMarks.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState
               tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.blank from h_head]
      have h_write : t.write Symbol.blank = t := by
        rw [← h_head]; exact Tape.write_read t
      show ({ state := MachineState.halted HaltState.accept
              tape := applyMove (t.write Symbol.blank) Direction.stay } : Config 1) = _
      rw [h_write]; rfl

-- ============================================================================
-- Section 42: writePairAndHalt — write a 2-cell block (bit + mark-separator)
-- ============================================================================

/-- **`writePairAndHalt s1 s2`**: a 2-state TM that writes `s1` at the
    current head position, moves right, writes `s2`, then halt-accepts.

    Used in Phase 1 to deposit `[bit_value, Symbol.mark]` pairs at the
    scratch end: writePairAndHalt b Symbol.mark writes b (the saved x
    bit value) at past-scratch position, moves right, writes the
    Symbol.mark separator.

    After: position p = s1, position p+1 = s2, head at p+1.
    Step count: exactly 2 (one per cell written). -/
def writePairAndHalt (s1 s2 : Symbol) : TM 2 where
  start := ⟨0, by omega⟩
  transition := fun q _ =>
    if q.val = 0 then
      { nextState := MachineState.running ⟨1, by omega⟩
        write := s1
        move := Direction.right }
    else
      { nextState := MachineState.halted HaltState.accept
        write := s2
        move := Direction.stay }

/-- writePairAndHalt single-step at state 0: writes s1, moves right,
    transitions to state 1. -/
theorem step_writePairAndHalt_state0 (s1 s2 : Symbol) (t : Tape) :
    step (writePairAndHalt s1 s2)
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩
        tape := (t.write s1).moveRight } := by
  unfold step
  simp only
  show (let tr := (writePairAndHalt s1 s2).transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rfl

/-- writePairAndHalt single-step at state 1: writes s2, stays,
    halt-accept. -/
theorem step_writePairAndHalt_state1 (s1 s2 : Symbol) (t : Tape) :
    step (writePairAndHalt s1 s2)
        { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write s2 } := by
  unfold step
  simp only
  show (let tr := (writePairAndHalt s1 s2).transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rfl

/-- **writePairAndHalt accepts every input in exactly 2 steps**. -/
theorem writePairAndHalt_accepts (s1 s2 : Symbol) (x : BitString) :
    acceptsIn (writePairAndHalt s1 s2) x 2 := by
  refine ⟨2, Nat.le_refl _, ?_⟩
  show (step (writePairAndHalt s1 s2)
          (step (writePairAndHalt s1 s2)
            (initConfig (writePairAndHalt s1 s2) x))).state =
        MachineState.halted HaltState.accept
  show (step (writePairAndHalt s1 s2)
          (step (writePairAndHalt s1 s2)
            ⟨MachineState.running ⟨0, by omega⟩, initTape x⟩)).state =
        MachineState.halted HaltState.accept
  rw [step_writePairAndHalt_state0]
  exact congrArg Config.state
    (step_writePairAndHalt_state1 s1 s2 ((initTape x).write s1).moveRight)

/-- **Tape post-condition for `writePairAndHalt`** (2 steps from state 0):
    the result tape is `((t.write s1).moveRight).write s2` — `s1` written
    at the start cell, then `s2` one cell to the right (head on `s2`). -/
theorem writePairAndHalt_tape (s1 s2 : Symbol) (t : Tape) :
    (steps (writePairAndHalt s1 s2)
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ 2).tape =
      ((t.write s1).moveRight).write s2 := by
  show (step (writePairAndHalt s1 s2)
          (step (writePairAndHalt s1 s2)
            ⟨MachineState.running ⟨0, by omega⟩, t⟩)).tape = _
  rw [step_writePairAndHalt_state0, step_writePairAndHalt_state1]

/-- `writePairAndHalt` is running at state 0 for `i = 0` and state 1 for
    `i = 1` (it halts at step 2). Supplies the `h_run` hypothesis of
    `steps_seq_chain_tape'` when `writePairAndHalt` is a left stage. -/
theorem writePairAndHalt_running_le_one (s1 s2 : Symbol) (t : Tape)
    (i : Nat) (hi : i ≤ 1) :
    ∃ q, (steps (writePairAndHalt s1 s2)
        ⟨MachineState.running ⟨0, by omega⟩, t⟩ i).state = MachineState.running q := by
  rcases i with _ | _ | i
  · exact ⟨⟨0, by omega⟩, rfl⟩
  · exact ⟨⟨1, by omega⟩, congrArg Config.state (step_writePairAndHalt_state0 s1 s2 t)⟩
  · omega

/-- Full config of `writePairAndHalt` after its 2 steps: halt-accept with
    tape `((t.write s1).moveRight).write s2`. -/
theorem writePairAndHalt_config2 (s1 s2 : Symbol) (t : Tape) :
    steps (writePairAndHalt s1 s2) ⟨MachineState.running ⟨0, by omega⟩, t⟩ 2
      = ⟨MachineState.halted HaltState.accept, ((t.write s1).moveRight).write s2⟩ := by
  show step (writePairAndHalt s1 s2)
        (step (writePairAndHalt s1 s2) ⟨MachineState.running ⟨0, by omega⟩, t⟩) = _
  rw [step_writePairAndHalt_state0, step_writePairAndHalt_state1]

-- ============================================================================
-- Section 43: walkToPastScratchEnd composite
-- ============================================================================

/-- **`walkToPastScratchEnd`**: navigates from a position in the
    remaining-x region (head at a non-blank x bit) to the past-scratch
    blank position, traversing the delim and any existing scratch cells.

    Implementation: `seq walkRightToBlank (seq moveRightOnce walkRightToBlank)`.

    Behavior trace from head at x[k] (non-blank, with x[k+1..|x|-1]
    non-blank, then delim blank, then scratch [bit, mark, ...] of length
    2j, then past-scratch blank):

      Phase 1 (walkRightToBlank): walks through x[k..|x|-1] (the |x|-k
        remaining bits, all non-blank since marks are treated as
        non-blank by walkRightToBlank), halts at delim. Steps: |x|-k+1.
      Phase 2 (moveRightOnce): crosses delim. 1 step.
      Phase 3 (walkRightToBlank): walks through scratch's 2j cells (all
        non-blank), halts at past-scratch blank. Steps: 2j+1 (for j ≥ 1)
        or 1 (for j = 0, immediate halt).

    Total: (|x|-k+1) + 1 + (2j+1) = |x|-k+2j+3 steps.

    Used as the "navigate to deposit point" sub-routine of Phase 1's
    save-one-x-bit cycle. -/
def walkToPastScratchEnd : TM (1 + (1 + 1)) :=
  seq walkRightToBlank (seq moveRightOnce walkRightToBlank)

/-- **`walkBackToNextRightmostXBit`**: navigates from the head's
    current position (past-scratch + 1, i.e., the mark separator of the
    just-written pair) back through scratch, past delim, through the
    consumed-blank region, to the next rightmost remaining x bit (or to
    a Symbol.mark sentinel at position -1 if x is fully consumed).

    Layout expected:
      [Symbol.mark sentinel at position -1]
      ++ [remaining x bits at positions 0..|x|-2-k]
      ++ [consumed blanks at positions |x|-1-k..|x|-1]
      ++ [delim blank at |x|]
      ++ [scratch (k+1 [bit, mark] pairs) at |x|+1..|x|+2(k+1)]
      ++ [past-scratch blanks at |x|+2(k+1)+1+]

    Implementation: `seq walkLeftToBlank (seq moveLeftOnce walkLeftToNonblank)`.

    Behavior trace from head at scratch's last mark (position |x|+2(k+1)):
      Phase 1 (walkLeftToBlank): skips scratch (all non-blank) leftward,
        halts at delim blank. Steps: 2(k+1)+1.
      Phase 2 (moveLeftOnce): crosses delim. Head now at position |x|-1
        (a consumed blank). 1 step.
      Phase 3 (walkLeftToNonblank): walks left through consumed blanks
        (k+1 cells), halts at the next non-blank — either the rightmost
        remaining x bit (position |x|-2-k) for k+1 < |x|, or the
        Symbol.mark sentinel (position -1) for k+1 = |x|. Steps: k+2.

    Total: 2(k+1)+1 + 1 + k+2 = 3k+6 steps.

    The head's final symbol distinguishes "more x to process"
    (zero/one) from "x exhausted" (mark sentinel), which Phase 1's
    outer loop dispatches on. -/
def walkBackToNextRightmostXBit : TM (1 + (1 + 1)) :=
  seq walkLeftToBlank (seq moveLeftOnce walkLeftToNonblank)

-- ============================================================================
-- Section 44: saveOneXBit composite (Phase 1 single-iteration body)
-- ============================================================================

/-- **`saveOneXBit v`**: the full body of one Phase 1 iteration,
    parameterized by the x bit value `v ∈ {Symbol.zero, Symbol.one}`.

    The caller is responsible for having dispatched on the head's bit
    value before invoking this gadget (passing the correct `v`). The
    dispatch state machine reads the head, branches, and chains to
    `saveOneXBit Symbol.zero` or `saveOneXBit Symbol.one`.

    Composition (8 sub-stages via seq):

      1. writeAndHalt blank right       — consume x[k], moveRight to delim.
      2. moveRightOnce                  — cross delim.
      3. walkRightToBlank               — walk through scratch (if any)
                                          to past-scratch blank.
      4. writePairAndHalt v Symbol.mark — deposit [v, mark] at scratch end.
      5. walkLeftToBlank                — walk back through scratch to delim.
      6. moveLeftOnce                   — cross delim leftward.
      7. walkLeftToNonblank             — walk through consumed-blank
                                          region to next non-blank
                                          (next x bit OR sentinel mark).

    Final state count: 1 + 1 + 1 + 2 + 1 + 1 + 1 = 8 states (via
    right-associated seq).

    After execution:
      - x[k] is blank (consumed).
      - Scratch has gained a [v, mark] pair at its end.
      - Head is at the next rightmost remaining x bit (zero/one) OR
        at the Symbol.mark sentinel at position -1 (x exhausted).

    The caller's outer loop dispatches on this head symbol to either
    continue (zero/one) or transition to Phase 2 (mark). -/
def saveOneXBit (v : Symbol) : TM
    (1 + (1 + (1 + (2 + (1 + 1))))) :=
  seq (writeAndHalt Symbol.blank Direction.right)       -- consume x[k], moveRight
    (seq walkRightToNonblank                             -- skip consumed blanks → delim mark
      (seq walkRightToBlank                              -- through delim + scratch → past-scratch
        (seq (writePairAndHalt v Symbol.mark)            -- deposit [v, mark]
          (seq walkLeftToBlank                           -- back through scratch + delim → consumed region
            walkLeftToNonblank))))                       -- through consumed blanks → next bit / sentinel

/-- **saveOneXBit stages 5–6** (`seq walkLeftToBlank walkLeftToNonblank`):
    from the post-deposit config `⟨pre ++ blank :: (replicate c' blank ++
    [b] ++ bs), head0, right0⟩` (pre, head0 non-blank), the return walk
    halts at `b` with the consumed blanks pushed onto the right. -/
theorem sox_S56 (pre : List Symbol) (c' : Nat) (b : Symbol)
    (bs right0 : List Symbol) (head0 : Symbol)
    (h_head0 : head0 ≠ Symbol.blank) (h_pre : ∀ s ∈ pre, s ≠ Symbol.blank)
    (h_b : b ≠ Symbol.blank) :
    ∃ N, steps (seq walkLeftToBlank walkLeftToNonblank)
        ⟨MachineState.running (seq walkLeftToBlank walkLeftToNonblank).start,
          ⟨pre ++ Symbol.blank :: (List.replicate c' Symbol.blank ++ [b] ++ bs),
            head0, right0⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (pre.reverse ++ head0 :: right0)⟩⟩ := by
  refine ⟨pre.length + 1 + 1 + (c' + 2), ?_⟩
  exact steps_seq_chain_tape' walkLeftToBlank walkLeftToNonblank
    ⟨pre ++ Symbol.blank :: (List.replicate c' Symbol.blank ++ [b] ++ bs), head0, right0⟩
    ⟨List.replicate c' Symbol.blank ++ [b] ++ bs, Symbol.blank, pre.reverse ++ head0 :: right0⟩
    ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (pre.reverse ++ head0 :: right0)⟩
    (pre.length + 1) (c' + 2)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkLeftToBlank_interior_running_at i right0 pre
        (List.replicate c' Symbol.blank ++ [b] ++ bs) head0 h_head0 h_pre hi⟩)
    (walkLeftToBlank_interior_acceptsAt pre
      (List.replicate c' Symbol.blank ++ [b] ++ bs) h_head0 h_pre)
    (walkLeftToBlank_interior_tape_at pre
      (List.replicate c' Symbol.blank ++ [b] ++ bs) h_head0 h_pre)
    (walkLeftToNonblank_acceptsAt c' b bs h_b)
    (walkLeftToNonblank_tape_at c' b bs h_b)

/-- **saveOneXBit stages 4–6** (`seq (writePairAndHalt v mark) (S5;S6)`):
    from the post-`walkRightToBlank` config (head at past-scratch blank),
    deposit `[v, mark]` and run the return walk. -/
theorem sox_S456 (v b : Symbol) (S bs : List Symbol) (c' : Nat)
    (h_v : v ≠ Symbol.blank) (h_b : b ≠ Symbol.blank) (h_S : ∀ s ∈ S, s ≠ Symbol.blank) :
    ∃ N, steps
        (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))
        ⟨MachineState.running
          (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)).start,
          ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs),
            Symbol.blank, []⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩⟩ := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  have h_pre56 : ∀ s ∈ v :: (S.reverse ++ [Symbol.mark]), s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact h_v
    · rcases List.mem_append.mp hs' with hs'' | hs''
      · exact h_S s (List.mem_reverse.mp hs'')
      · rcases List.mem_singleton.mp hs'' with rfl
        exact h_mark
  obtain ⟨N56, hN56⟩ :=
    sox_S56 (v :: (S.reverse ++ [Symbol.mark])) c' b bs [] Symbol.mark h_mark h_pre56 h_b
  have h_rev : (v :: (S.reverse ++ [Symbol.mark])).reverse ++ [Symbol.mark]
      = Symbol.mark :: (S ++ [v, Symbol.mark]) := by
    simp [List.reverse_append, List.reverse_reverse]
  rw [h_rev] at hN56
  refine ⟨1 + 1 + N56, ?_⟩
  refine steps_seq_chain_tape' (writePairAndHalt v Symbol.mark)
    (seq walkLeftToBlank walkLeftToNonblank)
    ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs),
      Symbol.blank, []⟩
    ⟨(v :: (S.reverse ++ [Symbol.mark])) ++
        Symbol.blank :: (List.replicate c' Symbol.blank ++ [b] ++ bs), Symbol.mark, []⟩
    ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩
    1 N56
    (fun i hi => writePairAndHalt_running_le_one v Symbol.mark _ i hi)
    (congrArg Config.state (writePairAndHalt_config2 v Symbol.mark _))
    ?_ ?_ ?_
  · -- h_tape1
    show (steps (writePairAndHalt v Symbol.mark)
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs),
                Symbol.blank, []⟩⟩ 2).tape = _
    rw [writePairAndHalt_config2]
    rfl
  · exact congrArg Config.state hN56
  · exact congrArg Config.tape hN56

/-- **saveOneXBit stages 3–6** (the back half, `seq walkRightToBlank
    (S4;S5;S6)`): from the post-S2 config `⟨replicate (c'+1) blank ++ [b]
    ++ bs, mark, S⟩` (head at the delim mark), walk through delim+scratch,
    deposit `[v, mark]`, and walk back to `b`. -/
theorem sox_S3456 (v b : Symbol) (S bs : List Symbol) (c' : Nat)
    (h_v : v ≠ Symbol.blank) (h_b : b ≠ Symbol.blank) (h_S : ∀ s ∈ S, s ≠ Symbol.blank) :
    ∃ N, steps
        (seq walkRightToBlank
          (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)))
        ⟨MachineState.running
          (seq walkRightToBlank
            (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))).start,
          ⟨List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs, Symbol.mark, S⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩⟩ := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  obtain ⟨N456, hN456⟩ := sox_S456 v b S bs c' h_v h_b h_S
  refine ⟨S.length + 1 + 1 + N456, ?_⟩
  exact steps_seq_chain_tape' walkRightToBlank
    (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))
    ⟨List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs, Symbol.mark, S⟩
    ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs),
      Symbol.blank, []⟩
    ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩
    (S.length + 1) N456
    (fun i hi => ⟨⟨0, by omega⟩,
      walkRightToBlank_running_at i
        (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs) S Symbol.mark h_mark h_S hi⟩)
    (walkRightToBlank_acceptsAt S h_mark h_S)
    (walkRightToBlank_tape_at S h_mark h_S)
    (congrArg Config.state hN456)
    (congrArg Config.tape hN456)

/-- **`saveOneXBit v` single-iteration tape post-condition.** From the
    Phase-1 layout `⟨b :: bs, v, replicate c blank ++ [mark] ++ S⟩` (head
    at the current bit `v`; `bs` the remaining bits reversed then the
    sentinel; `c` consumed bits; `mark` the delim; `S` the scratch,
    rightmost-bit-first), one iteration consumes `v`, appends the pair
    `[v, mark]` to the scratch, and lands the head on `b` (the next bit /
    sentinel) with the consumed region grown by one:
    `(b::bs, v, c, S) → (bs, b, c+1, S ++ [v, mark])`. This is the
    load-bearing per-iteration step for `phase1Loop`. -/
theorem saveOneXBit_iter (v b : Symbol) (bs S : List Symbol) (c : Nat)
    (h_v : v ≠ Symbol.blank) (h_b : b ≠ Symbol.blank)
    (h_S : ∀ s ∈ S, s ≠ Symbol.blank) :
    ∃ N, steps (saveOneXBit v)
        ⟨MachineState.running (saveOneXBit v).start,
          ⟨b :: bs, v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨bs, b, List.replicate (c + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩⟩ := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  -- The back half from t2 = ⟨replicate (c+1) blank ++ [b] ++ bs, mark, S⟩.
  obtain ⟨Nbh, hbh⟩ := sox_S3456 v b S bs c h_v h_b h_S
  cases c with
  | zero =>
      -- c = 0: S1 lands head on the delim mark; S2 halts in 1 step. The
      -- post-S1 tape t1 = ⟨blank :: b :: bs, mark, S⟩ is defeq to hbh's
      -- input ⟨replicate 1 ++ [b] ++ bs, mark, S⟩.
      have h_S2bh : steps
          (seq walkRightToNonblank
            (seq walkRightToBlank
              (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))))
          ⟨MachineState.running
            (seq walkRightToNonblank
              (seq walkRightToBlank
                (seq (writePairAndHalt v Symbol.mark)
                  (seq walkLeftToBlank walkLeftToNonblank)))).start,
            ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩⟩ (0 + 1 + Nbh)
          = ⟨MachineState.halted HaltState.accept,
              ⟨bs, b, List.replicate (0 + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩⟩ := by
        refine steps_seq_chain_tape' walkRightToNonblank _
          ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩
          ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩ _ 0 Nbh
          (fun i hi => ⟨⟨0, by omega⟩, by rcases Nat.le_zero.mp hi with rfl; rfl⟩)
          (congrArg Config.state
            (step_walkRightToNonblank_nonblank ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩ h_mark))
          ?_ (congrArg Config.state hbh) (congrArg Config.tape hbh)
        show (step walkRightToNonblank
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩⟩).tape = _
        rw [step_walkRightToNonblank_nonblank _ h_mark]
      refine ⟨0 + 1 + (0 + 1 + Nbh), ?_⟩
      refine steps_seq_chain_tape' (writeAndHalt Symbol.blank Direction.right) _
        ⟨b :: bs, v, List.replicate 0 Symbol.blank ++ [Symbol.mark] ++ S⟩
        ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩ _ 0 (0 + 1 + Nbh)
        (fun i hi => ⟨⟨0, by omega⟩, by rcases Nat.le_zero.mp hi with rfl; rfl⟩)
        (congrArg Config.state
          (step_writeAndHalt Symbol.blank Direction.right
            ⟨b :: bs, v, List.replicate 0 Symbol.blank ++ [Symbol.mark] ++ S⟩))
        ?_ (congrArg Config.state h_S2bh) (congrArg Config.tape h_S2bh)
      show (step (writeAndHalt Symbol.blank Direction.right)
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨b :: bs, v, List.replicate 0 Symbol.blank ++ [Symbol.mark] ++ S⟩⟩).tape = _
      rw [step_writeAndHalt]
      rfl
  | succ c'' =>
      -- c ≥ 1: post-S1 t1 = ⟨blank :: b :: bs, blank, replicate c'' ++ [mark] ++ S⟩;
      -- S2 (walkRightToNonblank) walks the c'' consumed blanks to the delim
      -- mark in c'' + 2 steps. Bridge hbh's input to that output form.
      have hb : ∀ (n : Nat) (r : List Symbol),
          List.replicate n Symbol.blank ++ Symbol.blank :: r =
            List.replicate (n + 1) Symbol.blank ++ r := by
        intro n
        induction n with
        | zero => intro r; rfl
        | succ m ihm =>
            intro r
            show (Symbol.blank :: List.replicate m Symbol.blank) ++ Symbol.blank :: r =
                 (Symbol.blank :: List.replicate (m + 1) Symbol.blank) ++ r
            rw [List.cons_append, List.cons_append, ihm r]
      have h_lst : List.replicate (c'' + 1 + 1) Symbol.blank ++ [b] ++ bs
          = List.replicate (c'' + 1) Symbol.blank ++ Symbol.blank :: b :: bs := by
        rw [List.append_assoc]
        exact (hb (c'' + 1) (b :: bs)).symm
      rw [h_lst] at hbh
      have h_S2bh : steps
          (seq walkRightToNonblank
            (seq walkRightToBlank
              (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))))
          ⟨MachineState.running
            (seq walkRightToNonblank
              (seq walkRightToBlank
                (seq (writePairAndHalt v Symbol.mark)
                  (seq walkLeftToBlank walkLeftToNonblank)))).start,
            ⟨Symbol.blank :: b :: bs, Symbol.blank,
              List.replicate c'' Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ (c'' + 1 + 1 + Nbh)
          = ⟨MachineState.halted HaltState.accept,
              ⟨bs, b,
                List.replicate (c'' + 1 + 1) Symbol.blank ++
                  (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩⟩ := by
        refine steps_seq_chain_tape' walkRightToNonblank _
          ⟨Symbol.blank :: b :: bs, Symbol.blank,
            List.replicate c'' Symbol.blank ++ [Symbol.mark] ++ S⟩
          ⟨List.replicate (c'' + 1) Symbol.blank ++ Symbol.blank :: b :: bs, Symbol.mark, S⟩
          _ (c'' + 1) Nbh
          (fun i hi => ⟨⟨0, by omega⟩,
            walkRightToNonblank_running_at i (Symbol.blank :: b :: bs) c'' Symbol.mark S h_mark hi⟩)
          (walkRightToNonblank_acceptsAt c'' Symbol.mark S h_mark)
          (walkRightToNonblank_tape_at c'' Symbol.mark S h_mark)
          (congrArg Config.state hbh) (congrArg Config.tape hbh)
      refine ⟨0 + 1 + (c'' + 1 + 1 + Nbh), ?_⟩
      refine steps_seq_chain_tape' (writeAndHalt Symbol.blank Direction.right) _
        ⟨b :: bs, v, List.replicate (c'' + 1) Symbol.blank ++ [Symbol.mark] ++ S⟩
        ⟨Symbol.blank :: b :: bs, Symbol.blank,
          List.replicate c'' Symbol.blank ++ [Symbol.mark] ++ S⟩
        _ 0 (c'' + 1 + 1 + Nbh)
        (fun i hi => ⟨⟨0, by omega⟩, by rcases Nat.le_zero.mp hi with rfl; rfl⟩)
        (congrArg Config.state
          (step_writeAndHalt Symbol.blank Direction.right
            ⟨b :: bs, v, List.replicate (c'' + 1) Symbol.blank ++ [Symbol.mark] ++ S⟩))
        ?_ (congrArg Config.state h_S2bh) (congrArg Config.tape h_S2bh)
      show (step (writeAndHalt Symbol.blank Direction.right)
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨b :: bs, v, List.replicate (c'' + 1) Symbol.blank ++ [Symbol.mark] ++ S⟩⟩).tape = _
      rw [step_writeAndHalt]
      rfl

/-- `sox_S56` strengthened with the running invariant (via `chain_full`). -/
theorem sox_S56_run (pre : List Symbol) (c' : Nat) (b : Symbol)
    (bs right0 : List Symbol) (head0 : Symbol)
    (h_head0 : head0 ≠ Symbol.blank) (h_pre : ∀ s ∈ pre, s ≠ Symbol.blank)
    (h_b : b ≠ Symbol.blank) :
    ∃ N, steps (seq walkLeftToBlank walkLeftToNonblank)
        ⟨MachineState.running (seq walkLeftToBlank walkLeftToNonblank).start,
          ⟨pre ++ Symbol.blank :: (List.replicate c' Symbol.blank ++ [b] ++ bs),
            head0, right0⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (pre.reverse ++ head0 :: right0)⟩⟩
    ∧ ∀ i < N, ∃ q, (steps (seq walkLeftToBlank walkLeftToNonblank)
        ⟨MachineState.running (seq walkLeftToBlank walkLeftToNonblank).start,
          ⟨pre ++ Symbol.blank :: (List.replicate c' Symbol.blank ++ [b] ++ bs),
            head0, right0⟩⟩ i).state = MachineState.running q := by
  refine ⟨pre.length + 1 + 1 + (c' + 2), ?_⟩
  have h := steps_seq_chain_full walkLeftToBlank walkLeftToNonblank
    ⟨pre ++ Symbol.blank :: (List.replicate c' Symbol.blank ++ [b] ++ bs), head0, right0⟩
    ⟨List.replicate c' Symbol.blank ++ [b] ++ bs, Symbol.blank, pre.reverse ++ head0 :: right0⟩
    ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (pre.reverse ++ head0 :: right0)⟩
    (pre.length + 1) (c' + 2)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkLeftToBlank_interior_running_at i right0 pre
        (List.replicate c' Symbol.blank ++ [b] ++ bs) head0 h_head0 h_pre hi⟩)
    (walkLeftToBlank_interior_acceptsAt pre
      (List.replicate c' Symbol.blank ++ [b] ++ bs) h_head0 h_pre)
    (walkLeftToBlank_interior_tape_at pre
      (List.replicate c' Symbol.blank ++ [b] ++ bs) h_head0 h_pre)
    (walkLeftToNonblank_acceptsAt c' b bs h_b)
    (walkLeftToNonblank_tape_at c' b bs h_b)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkLeftToNonblank_running_at i (pre.reverse ++ head0 :: right0) c' b bs h_b (by omega)⟩)
  exact ⟨h.1, fun i hi => h.2 i (by omega)⟩

/-- `sox_S456` strengthened with the running invariant. -/
theorem sox_S456_run (v b : Symbol) (S bs : List Symbol) (c' : Nat)
    (h_v : v ≠ Symbol.blank) (h_b : b ≠ Symbol.blank) (h_S : ∀ s ∈ S, s ≠ Symbol.blank) :
    ∃ N, steps
        (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))
        ⟨MachineState.running
          (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)).start,
          ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs),
            Symbol.blank, []⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩⟩
    ∧ ∀ i < N, ∃ q, (steps
        (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))
        ⟨MachineState.running
          (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)).start,
          ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs),
            Symbol.blank, []⟩⟩ i).state = MachineState.running q := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  have h_pre56 : ∀ s ∈ v :: (S.reverse ++ [Symbol.mark]), s ≠ Symbol.blank := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact h_v
    · rcases List.mem_append.mp hs' with hs'' | hs''
      · exact h_S s (List.mem_reverse.mp hs'')
      · rcases List.mem_singleton.mp hs'' with rfl
        exact h_mark
  obtain ⟨N56, hcfg, hrun⟩ :=
    sox_S56_run (v :: (S.reverse ++ [Symbol.mark])) c' b bs [] Symbol.mark h_mark h_pre56 h_b
  have h_rev : (v :: (S.reverse ++ [Symbol.mark])).reverse ++ [Symbol.mark]
      = Symbol.mark :: (S ++ [v, Symbol.mark]) := by
    simp [List.reverse_append, List.reverse_reverse]
  rw [h_rev] at hcfg
  refine ⟨1 + 1 + N56, ?_⟩
  have h := steps_seq_chain_full (writePairAndHalt v Symbol.mark)
    (seq walkLeftToBlank walkLeftToNonblank)
    ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs),
      Symbol.blank, []⟩
    ⟨(v :: (S.reverse ++ [Symbol.mark])) ++
        Symbol.blank :: (List.replicate c' Symbol.blank ++ [b] ++ bs), Symbol.mark, []⟩
    ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩
    1 N56
    (fun i hi => writePairAndHalt_running_le_one v Symbol.mark _ i hi)
    (congrArg Config.state (writePairAndHalt_config2 v Symbol.mark _))
    (by
      show (steps (writePairAndHalt v Symbol.mark)
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs),
                  Symbol.blank, []⟩⟩ 2).tape = _
      rw [writePairAndHalt_config2]
      rfl)
    (congrArg Config.state hcfg) (congrArg Config.tape hcfg) hrun
  exact ⟨h.1, fun i hi => h.2 i (by omega)⟩

/-- `sox_S3456` strengthened with the running invariant. -/
theorem sox_S3456_run (v b : Symbol) (S bs : List Symbol) (c' : Nat)
    (h_v : v ≠ Symbol.blank) (h_b : b ≠ Symbol.blank) (h_S : ∀ s ∈ S, s ≠ Symbol.blank) :
    ∃ N, steps
        (seq walkRightToBlank
          (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)))
        ⟨MachineState.running
          (seq walkRightToBlank
            (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))).start,
          ⟨List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs, Symbol.mark, S⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩⟩
    ∧ ∀ i < N, ∃ q, (steps
        (seq walkRightToBlank
          (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)))
        ⟨MachineState.running
          (seq walkRightToBlank
            (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))).start,
          ⟨List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs, Symbol.mark, S⟩⟩ i).state
        = MachineState.running q := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  obtain ⟨N456, hcfg, hrun⟩ := sox_S456_run v b S bs c' h_v h_b h_S
  refine ⟨S.length + 1 + 1 + N456, ?_⟩
  have h := steps_seq_chain_full walkRightToBlank
    (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))
    ⟨List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs, Symbol.mark, S⟩
    ⟨S.reverse ++ [Symbol.mark] ++ (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs),
      Symbol.blank, []⟩
    ⟨bs, b, List.replicate (c' + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩
    (S.length + 1) N456
    (fun i hi => ⟨⟨0, by omega⟩,
      walkRightToBlank_running_at i
        (List.replicate (c' + 1) Symbol.blank ++ [b] ++ bs) S Symbol.mark h_mark h_S hi⟩)
    (walkRightToBlank_acceptsAt S h_mark h_S)
    (walkRightToBlank_tape_at S h_mark h_S)
    (congrArg Config.state hcfg) (congrArg Config.tape hcfg) hrun
  exact ⟨h.1, fun i hi => h.2 i (by omega)⟩

/-- **`saveOneXBit_iter` strengthened with the running invariant.** Gives
    the consistent halt step `N`, the final tape, AND that the machine is
    running for every `i < N`. This is the full per-iteration package the
    Phase-1 loop body needs to feed `loop_with_exit_runs_body_then_loops`. -/
theorem saveOneXBit_run (v b : Symbol) (bs S : List Symbol) (c : Nat)
    (h_v : v ≠ Symbol.blank) (h_b : b ≠ Symbol.blank)
    (h_S : ∀ s ∈ S, s ≠ Symbol.blank) :
    ∃ N, steps (saveOneXBit v)
        ⟨MachineState.running (saveOneXBit v).start,
          ⟨b :: bs, v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨bs, b, List.replicate (c + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩⟩
    ∧ ∀ i < N, ∃ q, (steps (saveOneXBit v)
        ⟨MachineState.running (saveOneXBit v).start,
          ⟨b :: bs, v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i).state
        = MachineState.running q := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  cases c with
  | zero =>
      obtain ⟨Nbh, hbhcfg, hbhrun⟩ := sox_S3456_run v b S bs 0 h_v h_b h_S
      have hS2 := steps_seq_chain_full walkRightToNonblank
        (seq walkRightToBlank
          (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)))
        ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩
        ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩
        ⟨bs, b, List.replicate (0 + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩
        0 Nbh
        (fun i hi => ⟨⟨0, by omega⟩, by rcases Nat.le_zero.mp hi with rfl; rfl⟩)
        (congrArg Config.state
          (step_walkRightToNonblank_nonblank ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩ h_mark))
        (by
          show (step walkRightToNonblank
                  ⟨MachineState.running ⟨0, by omega⟩,
                    ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩⟩).tape = _
          rw [step_walkRightToNonblank_nonblank _ h_mark])
        (congrArg Config.state hbhcfg) (congrArg Config.tape hbhcfg) hbhrun
      refine ⟨0 + 1 + (0 + 1 + Nbh), ?_⟩
      have h := steps_seq_chain_full (writeAndHalt Symbol.blank Direction.right)
        (seq walkRightToNonblank
          (seq walkRightToBlank
            (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))))
        ⟨b :: bs, v, List.replicate 0 Symbol.blank ++ [Symbol.mark] ++ S⟩
        ⟨Symbol.blank :: b :: bs, Symbol.mark, S⟩
        ⟨bs, b, List.replicate (0 + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩
        0 (0 + 1 + Nbh)
        (fun i hi => ⟨⟨0, by omega⟩, by rcases Nat.le_zero.mp hi with rfl; rfl⟩)
        (congrArg Config.state
          (step_writeAndHalt Symbol.blank Direction.right
            ⟨b :: bs, v, List.replicate 0 Symbol.blank ++ [Symbol.mark] ++ S⟩))
        (by
          show (step (writeAndHalt Symbol.blank Direction.right)
                  ⟨MachineState.running ⟨0, by omega⟩,
                    ⟨b :: bs, v, List.replicate 0 Symbol.blank ++ [Symbol.mark] ++ S⟩⟩).tape = _
          rw [step_writeAndHalt]; rfl)
        (congrArg Config.state hS2.1) (congrArg Config.tape hS2.1)
        (fun i hi => hS2.2 i (by omega))
      exact ⟨h.1, fun i hi => h.2 i (by omega)⟩
  | succ c'' =>
      have hb : ∀ (n : Nat) (r : List Symbol),
          List.replicate n Symbol.blank ++ Symbol.blank :: r =
            List.replicate (n + 1) Symbol.blank ++ r := by
        intro n
        induction n with
        | zero => intro r; rfl
        | succ m ihm =>
            intro r
            show (Symbol.blank :: List.replicate m Symbol.blank) ++ Symbol.blank :: r =
                 (Symbol.blank :: List.replicate (m + 1) Symbol.blank) ++ r
            rw [List.cons_append, List.cons_append, ihm r]
      have h_lst : List.replicate (c'' + 1 + 1) Symbol.blank ++ [b] ++ bs
          = List.replicate (c'' + 1) Symbol.blank ++ Symbol.blank :: b :: bs := by
        rw [List.append_assoc]
        exact (hb (c'' + 1) (b :: bs)).symm
      obtain ⟨Nbh, hbhcfg, hbhrun⟩ := sox_S3456_run v b S bs (c'' + 1) h_v h_b h_S
      rw [h_lst] at hbhcfg hbhrun
      have hS2 := steps_seq_chain_full walkRightToNonblank
        (seq walkRightToBlank
          (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank)))
        ⟨Symbol.blank :: b :: bs, Symbol.blank,
          List.replicate c'' Symbol.blank ++ [Symbol.mark] ++ S⟩
        ⟨List.replicate (c'' + 1) Symbol.blank ++ Symbol.blank :: b :: bs, Symbol.mark, S⟩
        ⟨bs, b,
          List.replicate (c'' + 1 + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩
        (c'' + 1) Nbh
        (fun i hi => ⟨⟨0, by omega⟩,
          walkRightToNonblank_running_at i (Symbol.blank :: b :: bs) c'' Symbol.mark S h_mark hi⟩)
        (walkRightToNonblank_acceptsAt c'' Symbol.mark S h_mark)
        (walkRightToNonblank_tape_at c'' Symbol.mark S h_mark)
        (congrArg Config.state hbhcfg) (congrArg Config.tape hbhcfg) hbhrun
      refine ⟨0 + 1 + (c'' + 1 + 1 + Nbh), ?_⟩
      have h := steps_seq_chain_full (writeAndHalt Symbol.blank Direction.right)
        (seq walkRightToNonblank
          (seq walkRightToBlank
            (seq (writePairAndHalt v Symbol.mark) (seq walkLeftToBlank walkLeftToNonblank))))
        ⟨b :: bs, v, List.replicate (c'' + 1) Symbol.blank ++ [Symbol.mark] ++ S⟩
        ⟨Symbol.blank :: b :: bs, Symbol.blank,
          List.replicate c'' Symbol.blank ++ [Symbol.mark] ++ S⟩
        ⟨bs, b,
          List.replicate (c'' + 1 + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩
        0 (c'' + 1 + 1 + Nbh)
        (fun i hi => ⟨⟨0, by omega⟩, by rcases Nat.le_zero.mp hi with rfl; rfl⟩)
        (congrArg Config.state
          (step_writeAndHalt Symbol.blank Direction.right
            ⟨b :: bs, v, List.replicate (c'' + 1) Symbol.blank ++ [Symbol.mark] ++ S⟩))
        (by
          show (step (writeAndHalt Symbol.blank Direction.right)
                  ⟨MachineState.running ⟨0, by omega⟩,
                    ⟨b :: bs, v, List.replicate (c'' + 1) Symbol.blank ++ [Symbol.mark] ++ S⟩⟩).tape = _
          rw [step_writeAndHalt]; rfl)
        (congrArg Config.state hS2.1) (congrArg Config.tape hS2.1)
        (fun i hi => hS2.2 i (by omega))
      exact ⟨h.1, fun i hi => h.2 i (by omega)⟩

-- ============================================================================
-- Section 45: loop_with_exit combinator
--
-- Wraps a body TM, converting halt-accept transitions into loop-back-
-- to-start transitions, with an exit condition: when re-entering the
-- start state AND reading the specified exit symbol, halt-accept
-- instead of looping.
--
-- This is the reusable loop-control abstraction that Phase 1, 2, and
-- 3 of the counterPrepender all need.
-- ============================================================================

/-- **`loop_with_exit body exit_sym`**: lifts `body` into a looping
    version that re-enters `body.start` after each body completion,
    with an exit condition: when at `body.start` reading `exit_sym`,
    halt-accept rather than running the body's transition.

    Transition logic:
    - At `(body.start, exit_sym)`: halt-accept (loop exit).
    - At any other (q, r): run `body.transition q r`. If the result
      transitions to `halted HaltState.accept`, REWRITE it to
      `running body.start` (loop back). Otherwise pass through
      (including `halted HaltState.reject` for defensive halt). -/
def loop_with_exit {n : Nat} (body : TM n) (exit_sym : Symbol) : TM n where
  start := body.start
  transition := fun q r =>
    if q = body.start ∧ r = exit_sym then
      { nextState := MachineState.halted HaltState.accept
        write := r
        move := Direction.stay }
    else
      let tr := body.transition q r
      match tr.nextState with
      | MachineState.halted HaltState.accept =>
          { nextState := MachineState.running body.start
            write := tr.write
            move := tr.move }
      | _ => tr

/-- The loop's start state equals the body's start state. -/
theorem loop_with_exit_start {n : Nat} (body : TM n) (exit_sym : Symbol) :
    (loop_with_exit body exit_sym).start = body.start := rfl

/-- At the loop entry with the exit symbol, the loop halt-accepts. -/
theorem step_loop_with_exit_exit {n : Nat} (body : TM n) (exit_sym : Symbol)
    (t : Tape) (h_head : t.head = exit_sym) :
    step (loop_with_exit body exit_sym)
        { state := MachineState.running body.start, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  show (let tr := (loop_with_exit body exit_sym).transition body.start t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config n)) = _
  rw [show t.read = exit_sym from h_head]
  show (let tr := (loop_with_exit body exit_sym).transition body.start exit_sym
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config n)) = _
  show (let tr : Transition n :=
          (if body.start = body.start ∧ exit_sym = exit_sym then
              ⟨MachineState.halted HaltState.accept, exit_sym, Direction.stay⟩
            else
              match (body.transition body.start exit_sym).nextState with
              | MachineState.halted HaltState.accept =>
                  ⟨MachineState.running body.start,
                   (body.transition body.start exit_sym).write,
                   (body.transition body.start exit_sym).move⟩
              | _ => body.transition body.start exit_sym)
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config n)) = _
  rw [if_pos (And.intro rfl rfl)]
  show ({ state := MachineState.halted HaltState.accept
          tape := applyMove (t.write exit_sym) Direction.stay } : Config n) = _
  show ({ state := MachineState.halted HaltState.accept
          tape := t.write exit_sym } : Config n) = _
  have h_write : t.write exit_sym = t := by
    rw [← h_head]; exact Tape.write_read t
  rw [h_write]

/-- **Single-step body/loop correspondence.** At a running config `cfg`
    (state `running q`) that does NOT trigger the exit clause
    (`¬(q = body.start ∧ read = exit_sym)`) and whose body-transition does
    NOT halt-accept, `loop_with_exit body exit_sym` steps identically to
    `body`. During an accepting body run both hypotheses hold at every
    pre-halt step, so the loop mirrors the body up to the accepting step. -/
theorem step_loop_with_exit_match {n : Nat} (body : TM n) (exit_sym : Symbol)
    (cfg : Config n) (q : Fin n)
    (h_state : cfg.state = MachineState.running q)
    (h_noexit : ¬ (q = body.start ∧ cfg.tape.read = exit_sym))
    (h_nonacc : (body.transition q cfg.tape.read).nextState ≠
                  MachineState.halted HaltState.accept) :
    step (loop_with_exit body exit_sym) cfg = step body cfg := by
  have h_tr : (loop_with_exit body exit_sym).transition q cfg.tape.read =
      body.transition q cfg.tape.read := by
    show (if q = body.start ∧ cfg.tape.read = exit_sym then
            _
          else
            (match (body.transition q cfg.tape.read).nextState with
             | MachineState.halted HaltState.accept =>
                 { nextState := MachineState.running body.start
                   write := (body.transition q cfg.tape.read).write
                   move := (body.transition q cfg.tape.read).move }
             | _ => body.transition q cfg.tape.read)) =
         body.transition q cfg.tape.read
    rw [if_neg h_noexit]
    cases h : (body.transition q cfg.tape.read).nextState with
    | running q' => rfl
    | halted hs =>
        cases hs with
        | accept => exact absurd h h_nonacc
        | reject => rfl
  unfold step
  rw [h_state]
  show ({ state := ((loop_with_exit body exit_sym).transition q cfg.tape.read).nextState
          tape := applyMove (cfg.tape.write
                    ((loop_with_exit body exit_sym).transition q cfg.tape.read).write)
                    ((loop_with_exit body exit_sym).transition q cfg.tape.read).move } : Config n) =
        { state := (body.transition q cfg.tape.read).nextState
          tape := applyMove (cfg.tape.write (body.transition q cfg.tape.read).write)
                    (body.transition q cfg.tape.read).move }
  rw [h_tr]

/-- **Multi-step body/loop correspondence.** If `body` stays running for
    all `i ≤ k` and never triggers the exit clause for `i < k`, then
    `loop_with_exit body exit_sym` runs identically to `body` for `k`
    steps. Mirror of `steps_seq_left_match` for the loop wrapper. -/
theorem steps_loop_with_exit_match {n : Nat} (body : TM n) (exit_sym : Symbol)
    (cfg : Config n) (k : Nat)
    (h_run : ∀ i ≤ k, ∃ q, (steps body cfg i).state = MachineState.running q)
    (h_noexit : ∀ i < k, ¬ ((steps body cfg i).state =
        MachineState.running body.start ∧ (steps body cfg i).tape.read = exit_sym)) :
    steps (loop_with_exit body exit_sym) cfg k = steps body cfg k := by
  induction k with
  | zero => rfl
  | succ j ih =>
      have h_run_j : ∀ i ≤ j, ∃ q, (steps body cfg i).state = MachineState.running q :=
        fun i hi => h_run i (Nat.le_succ_of_le hi)
      have h_noexit_j : ∀ i < j, ¬ ((steps body cfg i).state =
          MachineState.running body.start ∧ (steps body cfg i).tape.read = exit_sym) :=
        fun i hi => h_noexit i (Nat.lt_succ_of_lt hi)
      have ih' := ih h_run_j h_noexit_j
      -- The (j+1)-th loop step = a single loop step from the j-th config,
      -- which (by step_loop_with_exit_match) equals body's j-th→(j+1) step.
      obtain ⟨q_j, hq_j⟩ := h_run j (Nat.le_succ j)
      obtain ⟨q_j1, hq_j1⟩ := h_run (j + 1) (Nat.le_refl _)
      -- body's transition at step j is not halt-accept (it stays running at j+1).
      have h_nonacc : (body.transition q_j (steps body cfg j).tape.read).nextState ≠
          MachineState.halted HaltState.accept := by
        intro h_acc
        have h1 : (steps body cfg (j + 1)).state = MachineState.halted HaltState.accept := by
          rw [steps_succ]
          unfold step
          rw [hq_j]
          show (body.transition q_j (steps body cfg j).tape.read).nextState =
            MachineState.halted HaltState.accept
          exact h_acc
        rw [h1] at hq_j1
        simp at hq_j1
      -- exit clause not triggered at step j.
      have h_noexit_j' := h_noexit j (Nat.lt_succ_self j)
      have h_noexit_cfg : ¬ (q_j = body.start ∧ (steps body cfg j).tape.read = exit_sym) := by
        intro ⟨hq, hr⟩
        exact h_noexit_j' ⟨by rw [hq_j]; rw [hq], hr⟩
      show step (loop_with_exit body exit_sym) (steps (loop_with_exit body exit_sym) cfg j) =
            step body (steps body cfg j)
      rw [ih']
      exact step_loop_with_exit_match body exit_sym (steps body cfg j) q_j hq_j
        h_noexit_cfg h_nonacc

/-- **Redirect single step.** At a running config that does not trigger
    the exit clause but whose body-transition halt-accepts,
    `loop_with_exit` does NOT halt — it redirects to `body.start` with the
    body's tape modification. (Mirror of `step_seq_redirect`.) -/
theorem step_loop_with_exit_redirect {n : Nat} (body : TM n) (exit_sym : Symbol)
    (cfg : Config n) (q : Fin n)
    (h_state : cfg.state = MachineState.running q)
    (h_noexit : ¬ (q = body.start ∧ cfg.tape.read = exit_sym))
    (h_acc : (body.transition q cfg.tape.read).nextState =
                MachineState.halted HaltState.accept) :
    step (loop_with_exit body exit_sym) cfg =
      { state := MachineState.running body.start
        tape := applyMove (cfg.tape.write (body.transition q cfg.tape.read).write)
                  (body.transition q cfg.tape.read).move } := by
  have h_tr : (loop_with_exit body exit_sym).transition q cfg.tape.read =
      { nextState := MachineState.running body.start
        write := (body.transition q cfg.tape.read).write
        move := (body.transition q cfg.tape.read).move } := by
    show (if q = body.start ∧ cfg.tape.read = exit_sym then
            _
          else
            (match (body.transition q cfg.tape.read).nextState with
             | MachineState.halted HaltState.accept =>
                 { nextState := MachineState.running body.start
                   write := (body.transition q cfg.tape.read).write
                   move := (body.transition q cfg.tape.read).move }
             | _ => body.transition q cfg.tape.read)) =
         ({ nextState := MachineState.running body.start
            write := (body.transition q cfg.tape.read).write
            move := (body.transition q cfg.tape.read).move } : Transition n)
    rw [if_neg h_noexit, h_acc]
  unfold step
  rw [h_state]
  show ({ state := ((loop_with_exit body exit_sym).transition q cfg.tape.read).nextState
          tape := applyMove (cfg.tape.write
                    ((loop_with_exit body exit_sym).transition q cfg.tape.read).write)
                    ((loop_with_exit body exit_sym).transition q cfg.tape.read).move } : Config n) =
        { state := MachineState.running body.start
          tape := applyMove (cfg.tape.write (body.transition q cfg.tape.read).write)
                    (body.transition q cfg.tape.read).move }
  rw [h_tr]

/-- **`loop_with_exit` runs the body then loops back.** If `body`
    halt-accepts at step `j + 1` from `cfg` (running for all `i ≤ j`,
    never triggering the exit clause for `i ≤ j`), then after `j + 1`
    steps `loop_with_exit body exit_sym` is back at `body.start` with the
    body's resulting tape — ready for the next iteration.

    This is the load-bearing lemma for every loop-based gadget
    (`phase1Loop`, `innerPrependLoop`, `phase3`): it converts a body
    accept-run into one loop iteration. -/
theorem loop_with_exit_runs_body_then_loops {n : Nat} (body : TM n)
    (exit_sym : Symbol) (cfg : Config n) (j : Nat)
    (h_run : ∀ i ≤ j, ∃ q, (steps body cfg i).state = MachineState.running q)
    (h_noexit : ∀ i ≤ j, ¬ ((steps body cfg i).state =
        MachineState.running body.start ∧ (steps body cfg i).tape.read = exit_sym))
    (h_acc : (steps body cfg (j + 1)).state = MachineState.halted HaltState.accept) :
    steps (loop_with_exit body exit_sym) cfg (j + 1) =
      { state := MachineState.running body.start
        tape := (steps body cfg (j + 1)).tape } := by
  -- The first j steps mirror the body exactly.
  have h_match := steps_loop_with_exit_match body exit_sym cfg j h_run
    (fun i hi => h_noexit i (Nat.le_of_lt hi))
  obtain ⟨q_j, hq_j⟩ := h_run j (Nat.le_refl j)
  -- body's transition at the j-th config halt-accepts.
  have h_acc_tr : (body.transition q_j (steps body cfg j).tape.read).nextState =
      MachineState.halted HaltState.accept := by
    rw [steps_succ] at h_acc
    unfold step at h_acc
    rw [hq_j] at h_acc
    exact h_acc
  have h_noexit_cfg : ¬ (q_j = body.start ∧ (steps body cfg j).tape.read = exit_sym) := by
    intro ⟨hq, hr⟩
    exact h_noexit j (Nat.le_refl j) ⟨by rw [hq_j, hq], hr⟩
  rw [steps_succ, h_match,
      step_loop_with_exit_redirect body exit_sym (steps body cfg j) q_j hq_j
        h_noexit_cfg h_acc_tr]
  -- Match the tape against body's (j+1)-th step.
  congr 1
  rw [steps_succ]
  unfold step
  rw [hq_j]

-- ============================================================================
-- Section 46: dispatch_by_bit combinator
--
-- Branches on the head's bit value at the dispatch state: zero dispatches
-- to m_zero, one dispatches to m_one, blank halt-rejects, mark halt-accepts.
-- Used by Phase 1's outer loop to dispatch on x bit value.
-- ============================================================================

/-- **`dispatch_by_bit m_zero m_one`**: a `1 + n_zero + n_one` state TM
    that reads the head's symbol at the start state and dispatches:

    - Symbol.zero  → enters m_zero from its start.
    - Symbol.one   → enters m_one from its start.
    - Symbol.blank → halt-reject (defensive; should not occur with
                     proper layout invariant).
    - Symbol.mark  → halt-accept (signals exit condition; this is the
                     symbol that `loop_with_exit` catches as the loop
                     exit when wrapping this dispatcher).

    State layout:
    - State 0: dispatch.
    - States 1..n_zero: m_zero lifted (m_zero state k → composite state 1+k).
    - States 1+n_zero..n_zero+n_one: m_one lifted (m_one state k →
      composite state 1+n_zero+k).

    When m_zero or m_one halts (accept or reject), the dispatcher
    halts with the same condition. The wrapping `loop_with_exit` then
    converts halt-accept to loop-back. -/
def dispatch_by_bit {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) : TM (1 + n_zero + n_one) where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    have h_q_lt : q.val < 1 + n_zero + n_one := q.isLt
    if h_q0 : q.val = 0 then
      -- Dispatch state.
      match r with
      | Symbol.zero =>
          { nextState := MachineState.running
              ⟨1 + m_zero.start.val, by
                have := m_zero.start.isLt
                omega⟩
            write := Symbol.zero
            move := Direction.stay }
      | Symbol.one =>
          { nextState := MachineState.running
              ⟨1 + n_zero + m_one.start.val, by
                have := m_one.start.isLt
                omega⟩
            write := Symbol.one
            move := Direction.stay }
      | Symbol.blank =>
          { nextState := MachineState.halted HaltState.reject
            write := Symbol.blank
            move := Direction.stay }
      | Symbol.mark =>
          { nextState := MachineState.halted HaltState.accept
            write := Symbol.mark
            move := Direction.stay }
    else if h_q_zero : q.val < 1 + n_zero then
      -- m_zero internal state. k = q.val - 1.
      have h_q_pos : q.val ≥ 1 := by omega
      have h_k : q.val - 1 < n_zero := by omega
      let tr := m_zero.transition ⟨q.val - 1, h_k⟩ r
      match tr.nextState with
      | MachineState.running q' =>
          { nextState := MachineState.running ⟨1 + q'.val, by
              have := q'.isLt
              omega⟩
            write := tr.write
            move := tr.move }
      | MachineState.halted h =>
          { nextState := MachineState.halted h
            write := tr.write
            move := tr.move }
    else
      -- m_one internal state. k = q.val - 1 - n_zero.
      have h_q_ge : q.val ≥ 1 + n_zero := by omega
      have h_k : q.val - 1 - n_zero < n_one := by omega
      let tr := m_one.transition ⟨q.val - 1 - n_zero, h_k⟩ r
      match tr.nextState with
      | MachineState.running q' =>
          { nextState := MachineState.running ⟨1 + n_zero + q'.val, by
              have := q'.isLt
              omega⟩
            write := tr.write
            move := tr.move }
      | MachineState.halted h =>
          { nextState := MachineState.halted h
            write := tr.write
            move := tr.move }

/-- The dispatch state of `dispatch_by_bit` is state 0. -/
theorem dispatch_by_bit_start {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) :
    @(dispatch_by_bit m_zero m_one).start.val = 0 := rfl

/-- Dispatch reading `zero` enters `m_zero` (state lifted by `+1`), tape
    unchanged (it rewrites `zero` over `zero` and stays). -/
theorem step_dispatch_by_bit_zero {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (t : Tape) (h_read : t.read = Symbol.zero) :
    step (dispatch_by_bit m_zero m_one)
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1 + m_zero.start.val, by
                   have := m_zero.start.isLt; omega⟩, tape := t } := by
  unfold step
  simp only
  rw [h_read]
  congr 1
  show t.write Symbol.zero = t
  rw [← h_read]; exact Tape.write_read t

/-- Dispatch reading `one` enters `m_one` (state lifted by `1 + n_zero`),
    tape unchanged. -/
theorem step_dispatch_by_bit_one {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (t : Tape) (h_read : t.read = Symbol.one) :
    step (dispatch_by_bit m_zero m_one)
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1 + n_zero + m_one.start.val, by
                   have := m_one.start.isLt; omega⟩, tape := t } := by
  unfold step
  simp only
  rw [h_read]
  congr 1
  show t.write Symbol.one = t
  rw [← h_read]; exact Tape.write_read t

/-- Dispatch reading `mark` halt-accepts (the loop-exit signal), tape
    unchanged. -/
theorem step_dispatch_by_bit_mark {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (t : Tape) (h_read : t.read = Symbol.mark) :
    step (dispatch_by_bit m_zero m_one)
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step
  simp only
  rw [h_read]
  congr 1
  show t.write Symbol.mark = t
  rw [← h_read]; exact Tape.write_read t

/-- Dispatch reading `blank` halt-rejects (defensive), tape unchanged. -/
theorem step_dispatch_by_bit_blank {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (t : Tape) (h_read : t.read = Symbol.blank) :
    step (dispatch_by_bit m_zero m_one)
        { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.reject, tape := t } := by
  unfold step
  simp only
  rw [h_read]
  congr 1
  show t.write Symbol.blank = t
  rw [← h_read]; exact Tape.write_read t

/-- State-lift for `dispatch_by_bit`'s `m_zero` embedding: a running
    `m_zero` state `q` maps to composite state `1 + q.val`; halts pass
    through unchanged. -/
def liftStateMZero {n_zero : Nat} (n_one : Nat) (s : MachineState n_zero) :
    MachineState (1 + n_zero + n_one) :=
  match s with
  | MachineState.running q => MachineState.running ⟨1 + q.val, by have := q.isLt; omega⟩
  | MachineState.halted h => MachineState.halted h

/-- The dispatcher's transition at an `m_zero`-lifted running state is
    the lifted `m_zero` transition (running results shift by `+1`, halts
    pass through). -/
theorem dispatch_transition_mzero {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (q : Fin n_zero) (r : Symbol) :
    (dispatch_by_bit m_zero m_one).transition
        ⟨1 + q.val, by have := q.isLt; omega⟩ r =
      { nextState := liftStateMZero n_one (m_zero.transition q r).nextState
        write := (m_zero.transition q r).write
        move := (m_zero.transition q r).move } := by
  show (if _ : (1 + q.val) = 0 then _
        else if _ : (1 + q.val) < 1 + n_zero then
          (match (m_zero.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).nextState with
           | MachineState.running q' =>
               ({ nextState := MachineState.running ⟨1 + q'.val, by have := q'.isLt; omega⟩
                  write := (m_zero.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).write
                  move := (m_zero.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).move } : Transition (1 + n_zero + n_one))
           | MachineState.halted h =>
               { nextState := MachineState.halted h
                 write := (m_zero.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).write
                 move := (m_zero.transition ⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ r).move })
        else _) = _
  rw [dif_neg (by omega : ¬(1 + q.val = 0)),
      dif_pos (by have := q.isLt; omega : (1 + q.val) < 1 + n_zero)]
  have h_idx : (⟨(1 + q.val) - 1, by have := q.isLt; omega⟩ : Fin n_zero) = q := by
    apply Fin.ext
    show (1 + q.val) - 1 = q.val
    omega
  rw [h_idx]
  cases h : (m_zero.transition q r).nextState with
  | running q' => rfl
  | halted hh => rfl

/-- **Multi-step `m_zero` correspondence.** From an `m_zero`-lifted
    configuration, `dispatch_by_bit` runs exactly like `m_zero` (states
    shifted by `+1`, halts passing through) — no hypothesis needed.
    Mirror of `steps_seq_right_match`. -/
theorem steps_dispatch_mzero {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (c : Config n_zero) (k : Nat) :
    steps (dispatch_by_bit m_zero m_one)
        { state := liftStateMZero n_one c.state, tape := c.tape } k =
      { state := liftStateMZero n_one (steps m_zero c k).state
        tape := (steps m_zero c k).tape } := by
  induction k with
  | zero => rfl
  | succ j ih =>
      show step (dispatch_by_bit m_zero m_one) (steps (dispatch_by_bit m_zero m_one) _ j) =
        { state := liftStateMZero n_one (step m_zero (steps m_zero c j)).state
          tape := (step m_zero (steps m_zero c j)).tape }
      rw [ih]
      -- Single dispatcher step from the lifted j-th m_zero config.
      cases h_state : (steps m_zero c j).state with
      | halted hs =>
          have h_halted : (steps m_zero c j).IsHalted := ⟨hs, h_state⟩
          rw [halted_stays h_halted]
          show step (dispatch_by_bit m_zero m_one)
                  { state := liftStateMZero n_one (MachineState.halted hs)
                    tape := (steps m_zero c j).tape } = _
          rw [halted_stays (⟨hs, rfl⟩ : Config.IsHalted
                ⟨liftStateMZero n_one (MachineState.halted hs), (steps m_zero c j).tape⟩),
              h_state]
      | running q =>
          have h_stepmz : step m_zero (steps m_zero c j) =
              { state := (m_zero.transition q (steps m_zero c j).tape.read).nextState
                tape := applyMove ((steps m_zero c j).tape.write
                          (m_zero.transition q (steps m_zero c j).tape.read).write)
                          (m_zero.transition q (steps m_zero c j).tape.read).move } := by
            unfold step; rw [h_state]
          show step (dispatch_by_bit m_zero m_one)
                  { state := MachineState.running ⟨1 + q.val, by have := q.isLt; omega⟩
                    tape := (steps m_zero c j).tape } =
                { state := liftStateMZero n_one (step m_zero (steps m_zero c j)).state
                  tape := (step m_zero (steps m_zero c j)).tape }
          rw [h_stepmz]
          unfold step
          simp only
          rw [dispatch_transition_mzero m_zero m_one q (steps m_zero c j).tape.read]

/-- State-lift for `dispatch_by_bit`'s `m_one` embedding: a running
    `m_one` state `q` maps to composite state `1 + n_zero + q.val`;
    halts pass through unchanged. -/
def liftStateMOne {n_zero n_one : Nat} (s : MachineState n_one) :
    MachineState (1 + n_zero + n_one) :=
  match s with
  | MachineState.running q => MachineState.running ⟨1 + n_zero + q.val, by have := q.isLt; omega⟩
  | MachineState.halted h => MachineState.halted h

/-- A lifted *running* `m_zero` state is never the dispatcher's start
    `running ⟨0,_⟩` (its index is `1 + q.val ≥ 1`). -/
theorem liftStateMZero_running_ne {n_zero n_one : Nat} (q : Fin n_zero)
    (h0 : 0 < 1 + n_zero + n_one) :
    liftStateMZero n_one (MachineState.running q) ≠ MachineState.running ⟨0, h0⟩ := by
  intro h
  simp only [liftStateMZero, MachineState.running.injEq, Fin.mk.injEq] at h
  omega

/-- A lifted *running* `m_one` state is never the dispatcher's start
    `running ⟨0,_⟩` (its index is `1 + n_zero + q.val ≥ 1`). -/
theorem liftStateMOne_running_ne {n_zero n_one : Nat} (q : Fin n_one)
    (h0 : 0 < 1 + n_zero + n_one) :
    liftStateMOne (n_zero := n_zero) (MachineState.running q) ≠ MachineState.running ⟨0, h0⟩ := by
  intro h
  simp only [liftStateMOne, MachineState.running.injEq, Fin.mk.injEq] at h
  omega

/-- The dispatcher's transition at an `m_one`-lifted running state is the
    lifted `m_one` transition (running results shift by `1 + n_zero`,
    halts pass through). -/
theorem dispatch_transition_mone {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (q : Fin n_one) (r : Symbol) :
    (dispatch_by_bit m_zero m_one).transition
        ⟨1 + n_zero + q.val, by have := q.isLt; omega⟩ r =
      { nextState := liftStateMOne (n_zero := n_zero) (m_one.transition q r).nextState
        write := (m_one.transition q r).write
        move := (m_one.transition q r).move } := by
  show (if _ : (1 + n_zero + q.val) = 0 then _
        else if _ : (1 + n_zero + q.val) < 1 + n_zero then _
        else
          (match (m_one.transition ⟨(1 + n_zero + q.val) - 1 - n_zero, by have := q.isLt; omega⟩ r).nextState with
           | MachineState.running q' =>
               ({ nextState := MachineState.running ⟨1 + n_zero + q'.val, by have := q'.isLt; omega⟩
                  write := (m_one.transition ⟨(1 + n_zero + q.val) - 1 - n_zero, by have := q.isLt; omega⟩ r).write
                  move := (m_one.transition ⟨(1 + n_zero + q.val) - 1 - n_zero, by have := q.isLt; omega⟩ r).move } : Transition (1 + n_zero + n_one))
           | MachineState.halted h =>
               { nextState := MachineState.halted h
                 write := (m_one.transition ⟨(1 + n_zero + q.val) - 1 - n_zero, by have := q.isLt; omega⟩ r).write
                 move := (m_one.transition ⟨(1 + n_zero + q.val) - 1 - n_zero, by have := q.isLt; omega⟩ r).move })) = _
  rw [dif_neg (by omega : ¬(1 + n_zero + q.val = 0)),
      dif_neg (by omega : ¬(1 + n_zero + q.val < 1 + n_zero))]
  have h_idx : (⟨(1 + n_zero + q.val) - 1 - n_zero, by have := q.isLt; omega⟩ : Fin n_one) = q := by
    apply Fin.ext
    show (1 + n_zero + q.val) - 1 - n_zero = q.val
    omega
  rw [h_idx]
  cases h : (m_one.transition q r).nextState with
  | running q' => rfl
  | halted hh => rfl

/-- **Multi-step `m_one` correspondence.** From an `m_one`-lifted
    configuration, `dispatch_by_bit` runs exactly like `m_one` (states
    shifted by `1 + n_zero`, halts passing through). Mirror of
    `steps_dispatch_mzero`. -/
theorem steps_dispatch_mone {n_zero n_one : Nat}
    (m_zero : TM n_zero) (m_one : TM n_one) (c : Config n_one) (k : Nat) :
    steps (dispatch_by_bit m_zero m_one)
        { state := liftStateMOne (n_zero := n_zero) c.state, tape := c.tape } k =
      { state := liftStateMOne (n_zero := n_zero) (steps m_one c k).state
        tape := (steps m_one c k).tape } := by
  induction k with
  | zero => rfl
  | succ j ih =>
      show step (dispatch_by_bit m_zero m_one) (steps (dispatch_by_bit m_zero m_one) _ j) =
        { state := liftStateMOne (n_zero := n_zero) (step m_one (steps m_one c j)).state
          tape := (step m_one (steps m_one c j)).tape }
      rw [ih]
      cases h_state : (steps m_one c j).state with
      | halted hs =>
          have h_halted : (steps m_one c j).IsHalted := ⟨hs, h_state⟩
          rw [halted_stays h_halted]
          show step (dispatch_by_bit m_zero m_one)
                  { state := liftStateMOne (n_zero := n_zero) (MachineState.halted hs)
                    tape := (steps m_one c j).tape } = _
          rw [halted_stays (⟨hs, rfl⟩ : Config.IsHalted
                ⟨liftStateMOne (n_zero := n_zero) (MachineState.halted hs), (steps m_one c j).tape⟩),
              h_state]
      | running q =>
          have h_stepmo : step m_one (steps m_one c j) =
              { state := (m_one.transition q (steps m_one c j).tape.read).nextState
                tape := applyMove ((steps m_one c j).tape.write
                          (m_one.transition q (steps m_one c j).tape.read).write)
                          (m_one.transition q (steps m_one c j).tape.read).move } := by
            unfold step; rw [h_state]
          show step (dispatch_by_bit m_zero m_one)
                  { state := MachineState.running ⟨1 + n_zero + q.val, by have := q.isLt; omega⟩
                    tape := (steps m_one c j).tape } =
                { state := liftStateMOne (n_zero := n_zero) (step m_one (steps m_one c j)).state
                  tape := (step m_one (steps m_one c j)).tape }
          rw [h_stepmo]
          unfold step
          simp only
          rw [dispatch_transition_mone m_zero m_one q (steps m_one c j).tape.read]

/-- **Phase-1 loop body, one iteration.** For
    `phase1OuterLoopBody = dispatch_by_bit (saveOneXBit zero) (saveOneXBit one)`,
    on a config whose head is a bit `v ∈ {zero, one}`: the body
    halt-accepts at step `N + 1` with `saveOneXBit`'s output tape, and is
    running for every `i ≤ N`. (Step 1 dispatches into the matching
    `saveOneXBit` branch; the remaining `N` steps run it via the dispatch
    correspondence and `saveOneXBit_run`.) This is the per-iteration step
    for `phase1Loop` via `loop_with_exit_runs_body_then_loops` (`j := N`). -/
theorem phase1Body_run (v b : Symbol) (bs S : List Symbol) (c : Nat)
    (h_v : v = Symbol.zero ∨ v = Symbol.one) (h_b : b ≠ Symbol.blank)
    (h_S : ∀ s ∈ S, s ≠ Symbol.blank) :
    ∃ N, steps (dispatch_by_bit (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨b :: bs, v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ (N + 1)
        = ⟨MachineState.halted HaltState.accept,
            ⟨bs, b, List.replicate (c + 1) Symbol.blank ++ (Symbol.mark :: (S ++ [v, Symbol.mark]))⟩⟩
    ∧ (∀ i ≤ N, ∃ q, (steps (dispatch_by_bit (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨b :: bs, v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i).state
        = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps (dispatch_by_bit (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨b :: bs, v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i).state
          = MachineState.running ⟨0, by omega⟩
        ∧ (steps (dispatch_by_bit (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨b :: bs, v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i).tape.read
          = Symbol.mark)) := by
  rcases h_v with rfl | rfl
  · -- v = zero
    obtain ⟨N, hcfg, hrun⟩ := saveOneXBit_run Symbol.zero b bs S c (by decide) h_b h_S
    have hstep1 : steps (dispatch_by_bit (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨b :: bs, Symbol.zero, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ 1
        = ⟨MachineState.running ⟨1 + (saveOneXBit Symbol.zero).start.val,
            by have := (saveOneXBit Symbol.zero).start.isLt; omega⟩,
           ⟨b :: bs, Symbol.zero, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ :=
      step_dispatch_by_bit_zero (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one) _ rfl
    refine ⟨N, ?_, ?_, ?_⟩
    · rw [show N + 1 = 1 + N from by omega, steps_add, hstep1]
      exact (steps_dispatch_mzero (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
              ⟨MachineState.running (saveOneXBit Symbol.zero).start,
                ⟨b :: bs, Symbol.zero, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ N).trans
        (by rw [hcfg]; rfl)
    · intro i hi
      rcases i with _ | i'
      · exact ⟨_, rfl⟩
      · rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1]
        obtain ⟨q', hq'⟩ := hrun i' (by omega)
        exact ⟨_, (congrArg Config.state
          (steps_dispatch_mzero (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
            ⟨MachineState.running (saveOneXBit Symbol.zero).start,
              ⟨b :: bs, Symbol.zero, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i')).trans
          (by rw [hq']; rfl)⟩
    · intro i hi
      rcases i with _ | i'
      · rintro ⟨_, hr⟩
        simp [Tape.read] at hr
      · rintro ⟨hs, _⟩
        obtain ⟨q', hq'⟩ := hrun i' (by omega)
        rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1] at hs
        have hst := congrArg Config.state
          (steps_dispatch_mzero (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
            ⟨MachineState.running (saveOneXBit Symbol.zero).start,
              ⟨b :: bs, Symbol.zero, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i')
        rw [hq'] at hst
        exact liftStateMZero_running_ne q' _ (hst.symm.trans hs)
  · -- v = one
    obtain ⟨N, hcfg, hrun⟩ := saveOneXBit_run Symbol.one b bs S c (by decide) h_b h_S
    have hstep1 : steps (dispatch_by_bit (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨b :: bs, Symbol.one, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ 1
        = step (dispatch_by_bit (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one))
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨b :: bs, Symbol.one, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ := rfl
    refine ⟨N, ?_, ?_, ?_⟩
    · rw [show N + 1 = 1 + N from by omega, steps_add, hstep1,
          step_dispatch_by_bit_one (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one) _ rfl]
      exact (steps_dispatch_mone (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
              ⟨MachineState.running (saveOneXBit Symbol.one).start,
                ⟨b :: bs, Symbol.one, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ N).trans
        (by rw [hcfg]; rfl)
    · intro i hi
      rcases i with _ | i'
      · exact ⟨_, rfl⟩
      · rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1,
            step_dispatch_by_bit_one (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one) _ rfl]
        obtain ⟨q', hq'⟩ := hrun i' (by omega)
        exact ⟨_, (congrArg Config.state
          (steps_dispatch_mone (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
            ⟨MachineState.running (saveOneXBit Symbol.one).start,
              ⟨b :: bs, Symbol.one, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i')).trans
          (by rw [hq']; rfl)⟩
    · intro i hi
      rcases i with _ | i'
      · rintro ⟨_, hr⟩
        simp [Tape.read] at hr
      · rintro ⟨hs, _⟩
        obtain ⟨q', hq'⟩ := hrun i' (by omega)
        rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1,
            step_dispatch_by_bit_one (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one) _ rfl] at hs
        have hst := congrArg Config.state
          (steps_dispatch_mone (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)
            ⟨MachineState.running (saveOneXBit Symbol.one).start,
              ⟨b :: bs, Symbol.one, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ i')
        rw [hq'] at hst
        exact liftStateMOne_running_ne q' _ (hst.symm.trans hs)

-- ============================================================================
-- Section 47: Phase 1 outer loop
-- ============================================================================

/-- **`phase1OuterLoopBody`**: the body of Phase 1's outer loop. Reads
    the head's bit at dispatch state and chains into the appropriate
    saveOneXBit sub-machine.

    Total states: 1 + 8 + 8 = 17. The body's halt-accept signals one
    of three terminal conditions:
    - Dispatch read Symbol.mark (loop exit — caught by loop_with_exit).
    - Dispatch read Symbol.blank (defensive halt-reject).
    - One save path completed (will be converted to loop-back by
      loop_with_exit). -/
@[reducible] def phase1OuterLoopBody :=
  dispatch_by_bit (saveOneXBit Symbol.zero) (saveOneXBit Symbol.one)

/-- **`phase1Loop`**: the full Phase 1 outer loop. Wraps the dispatcher
    in `loop_with_exit` with Symbol.mark as the exit symbol.

    Behavior: from a state where the head is at the rightmost remaining
    x bit (post-setup):
    - On zero/one: runs saveOneXBit for that bit, consumes the bit,
      deposits [bit, mark] in scratch, walks back to next bit. Loops.
    - On Symbol.mark (sentinel at position -1): halt-accept (Phase 1
      complete, transition to Phase 2). -/
def phase1Loop :=
  loop_with_exit phase1OuterLoopBody Symbol.mark

/-- The scratch contents `phase1Loop` deposits for a bit list (processing
    order): each bit `v` contributes `[v, mark]`. -/
def pairsOf : List Symbol → List Symbol
  | [] => []
  | v :: rest => v :: Symbol.mark :: pairsOf rest

/-- **Phase-1 outer loop, full run.** Processing the bit list `bits`
    (processing order, rightmost-first), the loop consumes every bit,
    appends `pairsOf bits` to the scratch, and halts at the sentinel mark
    with the consumed region grown by `bits.length`. -/
theorem phase1Loop_run : ∀ (bits : List Symbol) (c : Nat) (S : List Symbol),
    (∀ v ∈ bits, v = Symbol.zero ∨ v = Symbol.one) → (∀ s ∈ S, s ≠ Symbol.blank) →
    ∃ M, steps phase1Loop
        ⟨MachineState.running phase1OuterLoopBody.start,
          (match bits with
           | [] => ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩
           | v :: rest => ⟨rest ++ [Symbol.mark], v,
               List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩)⟩ M
      = ⟨MachineState.halted HaltState.accept,
          ⟨[], Symbol.mark, List.replicate (c + bits.length) Symbol.blank ++ [Symbol.mark]
            ++ (S ++ pairsOf bits)⟩⟩ := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  intro bits
  induction bits with
  | nil =>
      intro c S _ _
      refine ⟨1, ?_⟩
      unfold phase1Loop
      show step (loop_with_exit phase1OuterLoopBody Symbol.mark)
        ⟨MachineState.running phase1OuterLoopBody.start,
          ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ = _
      rw [step_loop_with_exit_exit phase1OuterLoopBody Symbol.mark
        ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩ rfl]
      simp [pairsOf]
  | cons v rest ih =>
      intro c S h_bits h_S
      have h_v : v = Symbol.zero ∨ v = Symbol.one := h_bits v (by simp)
      have h_rest : ∀ w ∈ rest, w = Symbol.zero ∨ w = Symbol.one :=
        fun w hw => h_bits w (List.mem_cons_of_mem v hw)
      have h_v_nb : v ≠ Symbol.blank := by rcases h_v with rfl | rfl <;> decide
      have h_S' : ∀ s ∈ S ++ [v, Symbol.mark], s ≠ Symbol.blank := by
        intro s hs
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hs
        rcases hs with h | rfl | rfl
        · exact h_S s h
        · exact h_v_nb
        · exact h_mark
      cases rest with
      | nil =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ := phase1Body_run v Symbol.mark [] S c h_v h_mark h_S
          obtain ⟨M, hM⟩ := ih (c + 1) (S ++ [v, Symbol.mark]) h_rest h_S'
          refine ⟨(N + 1) + M, ?_⟩
          unfold phase1Loop
          rw [steps_add,
            loop_with_exit_runs_body_then_loops phase1OuterLoopBody Symbol.mark
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg),
            show (steps phase1OuterLoopBody
                  ⟨MachineState.running phase1OuterLoopBody.start,
                    ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
                  (N + 1)).tape
                = ⟨[], Symbol.mark, List.replicate (c + 1) Symbol.blank ++ [Symbol.mark]
                    ++ (S ++ [v, Symbol.mark])⟩
              from (congrArg Config.tape hcfg).trans (by simp [List.append_assoc])]
          refine hM.trans ?_
          simp [pairsOf, List.append_assoc] <;> omega
      | cons r rest' =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ :=
            phase1Body_run v r (rest' ++ [Symbol.mark]) S c h_v
              (by rcases h_rest r (by simp) with rfl | rfl <;> decide) h_S
          obtain ⟨M, hM⟩ := ih (c + 1) (S ++ [v, Symbol.mark]) h_rest h_S'
          refine ⟨(N + 1) + M, ?_⟩
          unfold phase1Loop
          rw [steps_add,
            loop_with_exit_runs_body_then_loops phase1OuterLoopBody Symbol.mark
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨(r :: rest') ++ [Symbol.mark], v,
                  List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg),
            show (steps phase1OuterLoopBody
                  ⟨MachineState.running phase1OuterLoopBody.start,
                    ⟨(r :: rest') ++ [Symbol.mark], v,
                      List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
                  (N + 1)).tape
                = ⟨rest' ++ [Symbol.mark], r, List.replicate (c + 1) Symbol.blank ++ [Symbol.mark]
                    ++ (S ++ [v, Symbol.mark])⟩
              from (congrArg Config.tape hcfg).trans (by simp [List.append_assoc])]
          refine hM.trans ?_
          simp [pairsOf, List.append_assoc] <;> omega

/-- **`phase1Setup`**: prepares the tape for Phase 1's outer loop.
    From initConfig (head at position 0 = x[0]):
      1. moveLeftOnce: head at position -1 (originally blank).
      2. writeAndHalt mark right: writes Symbol.mark sentinel at -1,
         moves head to position 0.
      3. walkRightToBlank: walks through x to first blank past x
         (position |x|).
      4. writeAndHalt mark left: writes the **delim `mark`** at position
         |x| and moves head left to position |x|-1 (rightmost x bit).

    The delim is a `Symbol.mark` (not blank) so Phase 1's loop body can
    use it as a landmark to navigate from the consumed-x region (which
    becomes blank) across to the scratch — without this, the loop's
    `walkRightToBlank` would halt on consumed blanks and corrupt the
    scratch for |x| ≥ 2 (see `doc/WTF-BUG-phase1-multibit.md`).

    For non-empty x: head ends at x[|x|-1] (the rightmost x bit), ready
    for Phase 1's loop to process.

    4-state composite via right-associated seq. -/
def phase1Setup : TM (1 + (1 + (1 + 1))) :=
  seq moveLeftOnce
    (seq (writeAndHalt Symbol.mark Direction.right)
      (seq walkRightToBlank (writeAndHalt Symbol.mark Direction.left)))

/-- **`phase1 : TM ?`**: the full Phase 1 — setup followed by the loop.
    After execution:
      - x's bits at positions 0..|x|-1 are all blank (consumed).
      - Position -1 contains the Symbol.mark sentinel (untouched by
        the loop since the dispatcher halts when it reaches the
        sentinel).
      - Position |x| is the delim blank.
      - Positions |x|+1..|x|+2|x| contain |x| (bit, mark) pairs in
        reverse order: scratch[0..1] = [x[|x|-1], mark],
        scratch[2..3] = [x[|x|-2], mark], etc.
      - Past-scratch is blank.
      - Head is at the sentinel (position -1).

    Step count: O(|x|²). -/
def phase1 :=
  seq phase1Setup phase1Loop

-- ============================================================================
-- Section 47b: phase1 composition (phase1Setup ∘ phase1Loop)
-- ============================================================================

/-- **`phase1Setup` full behavior** (nonempty input `b :: rest`). The 4-step
    setup (`moveLeftOnce ; writeAndHalt mark right ; walkRightToBlank ;
    writeAndHalt mark left`) runs for `rest.length + 5` steps (running the
    whole way) and lands on the rightmost x-bit with the sentinel + delim
    marks placed, i.e. on the tape `⟨xs.reverse ++ [mark], mark, []⟩.moveLeft`
    where `xs = (b :: rest).map bitToSymbol`. -/
theorem phase1Setup_run (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) :
    (∀ i ≤ rest.length + 4, ∃ q,
       (steps phase1Setup ⟨MachineState.running phase1Setup.start, initTape (b :: rest)⟩ i).state
         = MachineState.running q) ∧
    (steps phase1Setup ⟨MachineState.running phase1Setup.start, initTape (b :: rest)⟩ (rest.length + 5)).state
      = MachineState.halted HaltState.accept ∧
    (steps phase1Setup ⟨MachineState.running phase1Setup.start, initTape (b :: rest)⟩ (rest.length + 5)).tape
      = (⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark, []⟩ : Tape).moveLeft := by
  have hxh_nb : bitToSymbol b ≠ Symbol.blank := bitToSymbol_ne_blank b
  have hxsT_nb : ∀ s ∈ rest.map bitToSymbol, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_map] at hs
    obtain ⟨b', _, rfl⟩ := hs; exact bitToSymbol_ne_blank b'
  -- the intermediate tapes
  -- tA = after moveLeftOnce; tB = after writeAndHalt mark right;
  -- tC = after walkRightToBlank; tD = after writeAndHalt mark left
  have h_run_triv : ∀ (M : TM 1) (t : Tape), ∀ i ≤ 0, ∃ q,
      (steps M ⟨MachineState.running ⟨0, by omega⟩, t⟩ i).state = MachineState.running q := by
    intro M t i hi; have : i = 0 := Nat.le_zero.mp hi; subst this
    exact ⟨⟨0, by omega⟩, rfl⟩
  -- M_c = walkRightToBlank on tB = ⟨[mark], (bitToSymbol b), (rest.map bitToSymbol)⟩
  -- M_d = writeAndHalt mark left on tC
  -- Level 1: seq walkRightToBlank (writeAndHalt mark left), from tB
  have hcd := steps_seq_chain_full walkRightToBlank (writeAndHalt Symbol.mark Direction.left)
    (⟨[Symbol.mark], (bitToSymbol b), (rest.map bitToSymbol)⟩ : Tape)
    (⟨(rest.map bitToSymbol).reverse ++ [(bitToSymbol b)] ++ [Symbol.mark], Symbol.blank, []⟩ : Tape)
    ((⟨(rest.map bitToSymbol).reverse ++ [(bitToSymbol b)] ++ [Symbol.mark], Symbol.blank, []⟩ : Tape).write Symbol.mark).moveLeft
    ((rest.map bitToSymbol).length + 1) 1
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToBlank_running_at i [Symbol.mark] (rest.map bitToSymbol) (bitToSymbol b) hxh_nb hxsT_nb hi⟩)
    (walkRightToBlank_acceptsAt (rest.map bitToSymbol) hxh_nb hxsT_nb)
    (walkRightToBlank_tape_at (rest.map bitToSymbol) hxh_nb hxsT_nb)
    (congrArg Config.state (step_writeAndHalt Symbol.mark Direction.left _))
    (congrArg Config.tape (step_writeAndHalt Symbol.mark Direction.left _))
    (fun i hi => h_run_triv _ _ i (by omega))
  -- Level 2: seq (writeAndHalt mark right) (seq walkRightToBlank (writeAndHalt mark left)), from tA
  have hbcd := steps_seq_chain_full (writeAndHalt Symbol.mark Direction.right)
    (seq walkRightToBlank (writeAndHalt Symbol.mark Direction.left))
    (⟨[], Symbol.blank, (bitToSymbol b) :: (rest.map bitToSymbol)⟩ : Tape)
    (⟨[Symbol.mark], (bitToSymbol b), (rest.map bitToSymbol)⟩ : Tape)
    ((⟨(rest.map bitToSymbol).reverse ++ [(bitToSymbol b)] ++ [Symbol.mark], Symbol.blank, []⟩ : Tape).write Symbol.mark).moveLeft
    0 ((rest.map bitToSymbol).length + 1 + 1 + 1)
    (fun i hi => h_run_triv _ _ i hi)
    (congrArg Config.state (step_writeAndHalt Symbol.mark Direction.right _))
    (congrArg Config.tape (step_writeAndHalt Symbol.mark Direction.right _))
    (by exact congrArg Config.state hcd.1)
    (by exact congrArg Config.tape hcd.1)
    (fun i hi => hcd.2 i (by omega))
  -- Level 3: phase1Setup = seq moveLeftOnce (seq (writeAndHalt mark right) (seq ...)), from initTape
  have habcd := steps_seq_chain_full moveLeftOnce
    (seq (writeAndHalt Symbol.mark Direction.right) (seq walkRightToBlank (writeAndHalt Symbol.mark Direction.left)))
    (initTape (b :: rest))
    (⟨[], Symbol.blank, (bitToSymbol b) :: (rest.map bitToSymbol)⟩ : Tape)
    ((⟨(rest.map bitToSymbol).reverse ++ [(bitToSymbol b)] ++ [Symbol.mark], Symbol.blank, []⟩ : Tape).write Symbol.mark).moveLeft
    0 (0 + 1 + ((rest.map bitToSymbol).length + 1 + 1 + 1))
    (fun i hi => h_run_triv _ _ i hi)
    (congrArg Config.state (step_moveLeftOnce _))
    (congrArg Config.tape (step_moveLeftOnce _))
    (by exact congrArg Config.state hbcd.1)
    (by exact congrArg Config.tape hbcd.1)
    (fun i hi => hbcd.2 i (by omega))
  -- assemble: phase1Setup = the level-3 seq; step count rest.length + 5
  have hstep : rest.length + 5 = 0 + 1 + (0 + 1 + ((rest.map bitToSymbol).length + 1 + 1 + 1)) := by
    simp only [List.length_map]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have := habcd.2 i (by simp only [List.length_map]; omega)
    exact this
  · rw [hstep]; exact congrArg Config.state habcd.1
  · rw [hstep,
        show ((b :: rest).map bitToSymbol).reverse
           = (rest.map bitToSymbol).reverse ++ [bitToSymbol b] from by
          simp only [List.map_cons, List.reverse_cons]]
    exact congrArg Config.tape habcd.1

/-- **`phase1` full tape post-condition** (nonempty input). From
    `initConfig (b :: rest)`, Phase 1 halt-accepts with x consumed and the
    scratch holding `pairsOf` of the reversed symbol list, head at the
    sentinel. -/
theorem phase1_tape (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) :
    ∃ N, steps phase1 ⟨MachineState.running phase1.start, initTape (b :: rest)⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨[], Symbol.mark, List.replicate (rest.length + 1) Symbol.blank ++ [Symbol.mark]
            ++ pairsOf ((b :: rest).map bitToSymbol).reverse⟩⟩ := by
  obtain ⟨hrun, hacc, htape⟩ := phase1Setup_run b rest
  obtain ⟨v, rest_b, hys⟩ : ∃ v rest_b, ((b :: rest).map bitToSymbol).reverse = v :: rest_b := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exfalso; have hl := congrArg List.length h
             simp [List.length_reverse, List.length_map] at hl
    | cons v rest_b => exact ⟨v, rest_b, rfl⟩
  have hbits : ∀ w ∈ v :: rest_b, w = Symbol.zero ∨ w = Symbol.one := by
    rw [← hys]; intro w hw
    rw [List.mem_reverse, List.mem_map] at hw
    obtain ⟨b', _, rfl⟩ := hw; cases b' <;> simp [bitToSymbol]
  obtain ⟨M, hM⟩ := phase1Loop_run (v :: rest_b) 0 [] hbits (by intro s hs; simp at hs)
  have htD : (⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark, []⟩ : Tape).moveLeft
           = ⟨rest_b ++ [Symbol.mark], v, [Symbol.mark]⟩ := by
    rw [hys]; simp [Tape.moveLeft]
  refine ⟨(rest.length + 4) + 1 + M, ?_⟩
  have hchain := steps_seq_chain_tape' phase1Setup phase1Loop
    (initTape (b :: rest))
    (⟨rest_b ++ [Symbol.mark], v, [Symbol.mark]⟩ : Tape)
    (⟨[], Symbol.mark, List.replicate (0 + (v :: rest_b).length) Symbol.blank ++ [Symbol.mark]
        ++ ([] ++ pairsOf (v :: rest_b))⟩ : Tape)
    (rest.length + 4) M
    hrun
    (by rw [show rest.length + 4 + 1 = rest.length + 5 from by omega]; exact hacc)
    (by rw [show rest.length + 4 + 1 = rest.length + 5 from by omega, htape, htD])
    (congrArg Config.state hM)
    (congrArg Config.tape hM)
  refine hchain.trans ?_
  -- bridge tfin to the stated final tape
  congr 1
  rw [← hys]
  simp [List.length_reverse, List.length_map]

-- ============================================================================
-- Section 48: Phase 2A — static K_0 zero prepend
-- ============================================================================

/-- **`writeKPlusOneZerosLeftOverwriting K`**: a `K + 1` state TM that
    writes `K + 1` zeros to the left at and from the current head
    position (overwriting whatever was there), then halts.

    Behavior trace from head at position p:
    - State 0: write zero at p (OVERWRITING the original symbol),
      moveLeft to p-1, go state 1.
    - States 1..K-1: write zero at p-1, p-2, ..., p-K+1, moveLeft each
      time, advance state.
    - State K (final): write zero at p-K, stay, halt-accept.

    Final tape: positions p-K..p are all zero. Head at p-K.

    Total zeros written: K+1. This is the "OVERWRITING" variant of
    prependKZeros, intended for Phase 2A where the sentinel mark at
    position -1 needs to be overwritten with a zero. -/
def writeKPlusOneZerosLeftOverwriting (K : Nat) : TM (K + 1) where
  start := ⟨0, by omega⟩
  transition := fun q _ =>
    if h_final : q.val = K then
      { nextState := MachineState.halted HaltState.accept
        write := Symbol.zero
        move := Direction.stay }
    else
      have h_lt_succ : q.val + 1 < K + 1 := by
        have := q.isLt
        omega
      { nextState := MachineState.running ⟨q.val + 1, h_lt_succ⟩
        write := Symbol.zero
        move := Direction.left }

/-- **`phase2A_const c`**: Phase 2A — prepend the constant `K_0 = c +
    tri(c)` zeros starting at the sentinel position -1, overwriting the
    sentinel mark.

    For c ≥ 1: K_0 = c + tri(c) ≥ 1. Uses
    writeKPlusOneZerosLeftOverwriting (K_0 - 1) which writes K_0 zeros
    contiguously at positions -1..-K_0.

    For c = 0: K_0 = 0. NOT handled by this definition; the caller's
    counterPrepender will branch on c = 0 to skip phase2A_const
    entirely (since per-pair Phase 3 alone suffices for c = 0). -/
def phase2A_const (c : Nat) (h_c : 1 ≤ c) :
    TM ((c + c * (c + 1) / 2 - 1) + 1) :=
  writeKPlusOneZerosLeftOverwriting (c + c * (c + 1) / 2 - 1)

-- ============================================================================
-- Section 49: Phase 3 foundational primitives
-- ============================================================================

/-- **`appendOneToCounter`**: walks right past existing counter ones
    (and any padding blanks) until reaching the past-counter blank,
    then writes Symbol.one there and halts.

    Implementation: `seq walkRightToBlank (writeAndHalt Symbol.one
                                            Direction.stay)`.

    Behavior trace from head at the first cell of a counter region (or
    past-counter blank if counter is empty):
      - walkRightToBlank: walks through any non-blank cells (existing
        counter ones), halts at past-counter blank.
      - writeAndHalt one stay: writes Symbol.one at past-counter
        position, stays, halts.

    After: counter has one more cell. Head at the just-written one.

    Step count from a position with j counter ones to the right:
      (j+1) (walk through j ones + 1 halt step) + 1 (write) = j+2. -/
def appendOneToCounter : TM (1 + 1) :=
  seq walkRightToBlank (writeAndHalt Symbol.one Direction.stay)

/-- **`writeSeparatorMark`**: writes a Symbol.mark at the current head
    position and halts. Used during Phase 3 setup to delimit the
    n-counter region from the scratch region.

    Implementation: `writeAndHalt Symbol.mark Direction.stay`. -/
def writeSeparatorMark : TM 1 := writeAndHalt Symbol.mark Direction.stay

/-- **`phase3Prelude`**: prepares the tape for Phase 3's outer loop.
    Walks from the head's current position (after Phase 2A, head is at
    position -K_0 = leftmost prepended zero) to the past-scratch
    position, then writes a Symbol.mark separator there.

    After execution: a separator mark is placed at position |x|+2|x|+1
    (just past scratch), demarcating the future n-counter region.

    Implementation traversal (from leftmost prepended zero):
      1. walkRightToBlank: walks through zeros, halts at first blank
         (= position 0, the first consumed x cell after Phase 1).
      2. walkRightToNonblank: walks through consumed x cells + delim
         (all blanks), halts at first non-blank (= position |x|+1,
         scratch start).
      3. walkRightToBlank: walks through scratch (bit + mark cells,
         all non-blank), halts at past-scratch blank.
      4. writeAndHalt mark stay: writes Symbol.mark at past-scratch
         position. -/
def phase3Prelude : TM (1 + (1 + (1 + 1))) :=
  seq walkRightToBlank
    (seq walkRightToNonblank
      (seq walkRightToBlank
        (writeAndHalt Symbol.mark Direction.stay)))

/-- **`walkFromNCounterToPair`**: 3-state walker that navigates LEFT
    from past-n-counter (head = blank) back to the rightmost remaining
    scratch pair's bit cell. Detects the scratch/n-counter boundary
    by the unique "two consecutive marks" pattern (last pair's mark +
    separator mark).

    Layout expected from head:
      [past-n-counter blank (head)]
      ... (more blanks or n-counter ones — uniform until separator)
      [n-counter ones]
      [separator mark]
      [scratch's last cell = mark]
      [scratch's last bit = zero/one]
      ... (more scratch pairs to the left) ...

    State machine:
    - State 0 (in/past n-counter): blank → moveLeft stay 0; one →
      moveLeft stay 0 (walking through n-counter); mark → moveLeft
      go state 1 (might be separator).
    - State 1 (last was mark, now reading separator's left neighbor):
      mark → moveLeft go state 2 (DOUBLE MARK: separator confirmed,
      we're now at scratch's bit cell); zero/one/blank → defensive
      halt-reject (malformed layout).
    - State 2 (at scratch's bit cell): zero/one → halt-accept (head
      at bit); blank/mark → defensive halt-reject. -/
def walkFromNCounterToPair : TM 3 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    if q.val = 0 then
      match r with
      | Symbol.blank =>
          { nextState := MachineState.running ⟨0, by omega⟩
            write := Symbol.blank
            move := Direction.left }
      | Symbol.one =>
          { nextState := MachineState.running ⟨0, by omega⟩
            write := Symbol.one
            move := Direction.left }
      | Symbol.mark =>
          { nextState := MachineState.running ⟨1, by omega⟩
            write := Symbol.mark
            move := Direction.left }
      | Symbol.zero =>
          -- Defensive: shouldn't appear in n-counter region with
          -- valid layout.
          { nextState := MachineState.halted HaltState.reject
            write := Symbol.zero
            move := Direction.stay }
    else if q.val = 1 then
      match r with
      | Symbol.mark =>
          { nextState := MachineState.running ⟨2, by omega⟩
            write := Symbol.mark
            move := Direction.left }
      | s =>
          -- Defensive: separator should be followed (going left) by
          -- another mark (scratch's last pair's mark).
          { nextState := MachineState.halted HaltState.reject
            write := s
            move := Direction.stay }
    else
      -- State 2: should be at scratch's bit cell.
      match r with
      | Symbol.zero =>
          { nextState := MachineState.halted HaltState.accept
            write := Symbol.zero
            move := Direction.stay }
      | Symbol.one =>
          { nextState := MachineState.halted HaltState.accept
            write := Symbol.one
            move := Direction.stay }
      | s =>
          { nextState := MachineState.halted HaltState.reject
            write := s
            move := Direction.stay }

-- ============================================================================
-- Section 50: Phase 3 per-iter body sub-gadgets
-- ============================================================================

/-- **`consumeScratchPair`**: writes `[blank, blank]` at the current
    and next position, overwriting a `[bit, mark]` scratch pair.

    Implementation: `writePairAndHalt Symbol.blank Symbol.blank`.

    Used by Phase 3 after `walkFromNCounterToPair` lands at the bit
    cell — this gadget consumes the [bit, mark] pair by overwriting
    both with blanks. After: head at the second blank (= where the
    mark was). -/
def consumeScratchPair : TM 2 :=
  writePairAndHalt Symbol.blank Symbol.blank

/-- **`walkToNextEmitPosition`**: 4-stage left-walk composite from a
    consumed scratch position back to the next x emit position.

    Input expectation: head at a blank position within the just-
    consumed scratch pair (e.g., immediately after consumeScratchPair).

    Implementation:
      seq walkLeftToNonblank        -- past just-consumed blanks
                                       to next scratch mark
        (seq walkLeftToBlank         -- through remaining scratch
                                       to delim blank
          (seq walkLeftToNonblank    -- through consumed-x blanks
                                       to leftmost non-blank
            moveRightOnce))           -- advance one to emit position

    Final position: leftmost blank in the x region (= position k for
    iter k, where x[k] should be written).

    Step count: O(scratch_remaining + |x| + K_so_far) for the three
    walks + 1 step. -/
def walkToNextEmitPosition : TM (1 + (1 + (1 + 1))) :=
  seq walkLeftToNonblank
    (seq walkLeftToBlank
      (seq walkLeftToNonblank
        moveRightOnce))

/-- **`emitBitAtEmitPosition v`**: writes bit value `v` at the current
    head position (= emit position k for the current iter).

    Implementation: `writeAndHalt v Direction.stay`.

    Caller dispatches on v (typically via dispatch_by_bit) to choose
    between Symbol.zero or Symbol.one. -/
def emitBitAtEmitPosition (v : Symbol) : TM 1 :=
  writeAndHalt v Direction.stay

/-- **`walkToLeftmostPrependedZero`**: 2-stage composite from the
    current emit position back to the leftmost prepended zero.

    Implementation: `seq walkLeftToBlank moveRightOnce`.

    From head at emit position (now containing the just-written bit):
      - walkLeftToBlank: walks through x bits already emitted (positions
        0..k-1 = bits + position k = just-emitted bit), then through
        K_0 prepended zeros + any additional prepended zeros from
        prior iters' inner loops, halts at first blank past leftmost
        zero (= position -K_so_far - 1, off the "real" tape).
      - moveRightOnce: head at position -K_so_far = leftmost zero. -/
def walkToLeftmostPrependedZero : TM (1 + 1) :=
  seq walkLeftToBlank moveRightOnce

/-- **`walkBackToPastNCounter`**: from leftmost prepended zero (head at
    leftmost), walk right through everything to past-n-counter blank.

    The walk traverses: prepended zeros → first blank (consumed-x) →
    consumed-x + delim → scratch → separator mark → n-counter →
    past-n-counter blank.

    Implementation: same composite as walkToPastScratchEnd, since the
    walks treat all non-blank symbols (including marks) as continuation.
    The "past-scratch end" terminology is for Phase 1; in Phase 3's
    layout, the first blank past scratch is past-n-counter (since
    separator + n-counter are also non-blank).

    Implementation:
      seq walkRightToBlank          -- through zeros to first blank
        (seq walkRightToNonblank    -- through consumed-x + delim
          walkRightToBlank)         -- through scratch + sep + n-counter -/
def walkBackToPastNCounter : TM (1 + (1 + 1)) :=
  seq walkRightToBlank
    (seq walkRightToNonblank walkRightToBlank)

/-- **`dispatch_by_one_or_mark m_proc`**: variant of `dispatch_by_bit`
    that branches on Symbol.one (→ m_proc) vs Symbol.mark (→ halt-accept,
    used as loop-exit signal). Used in Phase 3's inner prepend loop
    where the dispatch reads the rightmost non-blank past-n-counter:
    - one: rightmost n-counter cell — process it.
    - mark: separator — n-counter exhausted, exit inner loop.

    State layout:
    - State 0: dispatch.
    - States 1..n_proc: m_proc lifted.

    The wrapping `loop_with_exit` should use `Symbol.mark` as the exit
    symbol, matching the halt-accept on mark here. -/
def dispatch_by_one_or_mark {n_proc : Nat}
    (m_proc : TM n_proc) : TM (1 + n_proc) where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    have h_q_lt : q.val < 1 + n_proc := q.isLt
    if h_q0 : q.val = 0 then
      match r with
      | Symbol.one =>
          { nextState := MachineState.running
              ⟨1 + m_proc.start.val, by
                have := m_proc.start.isLt
                omega⟩
            write := Symbol.one
            move := Direction.stay }
      | Symbol.mark =>
          { nextState := MachineState.halted HaltState.accept
            write := Symbol.mark
            move := Direction.stay }
      | Symbol.blank =>
          -- Defensive: past-n-counter blank shouldn't be at dispatch
          -- (we walkLeftToNonblank first). Halt-accept = exit anyway.
          { nextState := MachineState.halted HaltState.accept
            write := Symbol.blank
            move := Direction.stay }
      | Symbol.zero =>
          -- Defensive: zero shouldn't be in n-counter region.
          { nextState := MachineState.halted HaltState.reject
            write := Symbol.zero
            move := Direction.stay }
    else
      have h_q_pos : q.val ≥ 1 := by omega
      have h_k : q.val - 1 < n_proc := by omega
      let tr := m_proc.transition ⟨q.val - 1, h_k⟩ r
      match tr.nextState with
      | MachineState.running q' =>
          { nextState := MachineState.running ⟨1 + q'.val, by
              have := q'.isLt
              omega⟩
            write := tr.write
            move := tr.move }
      | MachineState.halted h =>
          { nextState := MachineState.halted h
            write := tr.write
            move := tr.move }

/-- **`innerPrependProcessOne`**: the "process" body for the inner
    prepend loop, executed when the dispatcher reads Symbol.one (= a
    remaining n-counter cell).

    Sequence:
      1. Consume the n-counter one (write blank).
      2. Walk left to leftmost prepended zero.
      3. Prepend one zero (via prependKZeros 1 which writes 1 zero to
         the left of the current head; or more carefully via the
         overwriting variant).
      4. Walk back to past-n-counter.

    Implementation:
      seq (writeAndHalt Symbol.blank Direction.stay)
        (seq walkToLeftmostPrependedZero
          (seq (prependKZeros 1)
            walkBackToPastNCounter))

    State count: 1 + (2 + (2 + 3)) = 8. -/
def innerPrependProcessOne : TM (1 + (2 + (2 + 3))) :=
  seq (writeAndHalt Symbol.blank Direction.stay)
    (seq walkToLeftmostPrependedZero
      (seq (prependKZeros 1)
        walkBackToPastNCounter))

/-- **`innerPrependLoopBody`**: the body of the inner prepend loop.
    Walks left from past-n-counter to first non-blank, then dispatches:
    - one: process via innerPrependProcessOne.
    - mark: halt-accept (exit signal for loop_with_exit).

    Implementation:
      seq walkLeftToNonblank
        (dispatch_by_one_or_mark innerPrependProcessOne) -/
def innerPrependLoopBody : TM (1 + (1 + (1 + (2 + (2 + 3))))) :=
  seq walkLeftToNonblank
    (dispatch_by_one_or_mark innerPrependProcessOne)

/-- **`innerPrependLoop`**: the full inner prepend loop. Wraps the body
    with loop_with_exit using Symbol.mark as the exit signal.

    Behavior: from head at past-n-counter (blank), iterates the body
    until the n-counter is exhausted (= walkLeftToNonblank lands on
    separator mark, dispatcher signals exit). Each iter consumes one
    n-counter cell and prepends one zero to the left. -/
def innerPrependLoop :=
  loop_with_exit innerPrependLoopBody Symbol.mark

-- ============================================================================
-- Section 51: reject_to_accept combinator
-- ============================================================================

/-- **`reject_to_accept M`**: wraps a TM, converting all halt-reject
    transitions to halt-accept. Used by Phase 3 to convert the loop
    exit signal (halt-reject from the dispatcher's "scratch exhausted"
    case) into a clean halt-accept that composes with downstream seq.

    The semantics: any reject the body emits becomes an accept. Any
    accept passes through unchanged. Useful when an internal "exit"
    signal uses reject for control flow purposes but the outer
    composition needs the result as accept. -/
def reject_to_accept {n : Nat} (M : TM n) : TM n where
  start := M.start
  transition := fun q r =>
    let tr := M.transition q r
    match tr.nextState with
    | MachineState.halted HaltState.reject =>
        { nextState := MachineState.halted HaltState.accept
          write := tr.write
          move := tr.move }
    | _ => tr

/-- `reject_to_accept` preserves start state. -/
theorem reject_to_accept_start {n : Nat} (M : TM n) :
    (reject_to_accept M).start = M.start := rfl

-- ============================================================================
-- Section 52: Phase 3 outer loop body (sketched)
-- ============================================================================

/-- **`phase3PerBitChain v c`** (parameterized by bit value v and the
    constant c): the per-bit sequence executed after dispatching on
    the scratch bit value v.

    Stages:
      1. consumeScratchPair          — write [blank, blank] over [v, mark].
      2. walkToNextEmitPosition      — navigate left to emit position.
      3. emitBitAtEmitPosition v     — write v at emit position.
      4. walkToLeftmostPrependedZero — walk to leftmost prepended zero.
      5. prependKZeros (c + 1)       — static prepend of c+1 zeros.
      6. walkBackToPastNCounter      — walk to past-n-counter.
      7. innerPrependLoop            — dynamic prepend of k zeros via
                                       n-counter (where k is current
                                       n-counter size).
      8. appendOneToCounter          — increment n-counter by 1.
      9. moveRightOnce               — advance head past appended one
                                       to new past-n-counter.

    Per iter k, this chain prepends (c+1) static + k dynamic = c+k+1
    zeros, emits x[k] at position k, increments n-counter to k+1.

    Step count per iter: O(|x| + (c + k + 1) · (K_so_far + |x|)) =
    O((c+|x|)²) per iter, summing to O((c+|x|)³) over |x| iters. -/
def phase3PerBitChain (v : Symbol) (c : Nat) :=
  seq consumeScratchPair
    (seq walkToNextEmitPosition
      (seq (emitBitAtEmitPosition v)
        (seq walkToLeftmostPrependedZero
          (seq (prependKZeros (c + 1))
            (seq walkBackToPastNCounter
              (seq innerPrependLoop
                (seq appendOneToCounter moveRightOnce)))))))

-- ============================================================================
-- Section 53: loop_accept_to_back combinator
-- ============================================================================

/-- **`loop_accept_to_back M`**: wraps a TM, converting halt-accept
    transitions to loop-back-to-start. Unlike `loop_with_exit`, this
    has no explicit exit symbol — the only way to exit the loop is for
    the body to halt-reject. Useful when the body's exit logic is
    handled by reject signals (which pass through).

    Combined with `reject_to_accept` on the outside, this gives the
    pattern: body halts on reject (= internal exit), reject is lifted
    to accept (= clean halt for downstream seq composition). -/
def loop_accept_to_back {n : Nat} (M : TM n) : TM n where
  start := M.start
  transition := fun q r =>
    let tr := M.transition q r
    match tr.nextState with
    | MachineState.halted HaltState.accept =>
        { nextState := MachineState.running M.start
          write := tr.write
          move := tr.move }
    | _ => tr

/-- `loop_accept_to_back` preserves start state. -/
theorem loop_accept_to_back_start {n : Nat} (M : TM n) :
    (loop_accept_to_back M).start = M.start := rfl

-- ============================================================================
-- Section 54: Phase 3 outer loop body + full loop
-- ============================================================================

/-- **`phase3OuterLoopBody c`**: the body of Phase 3's outer loop,
    parameterized by the constant c.

    Structure: seq walkFromNCounterToPair (dispatch on bit value):
      - walkFromNCounterToPair: navigates from past-n-counter to
        scratch's rightmost bit. On scratch-empty case, halt-rejects
        (= exit signal).
      - dispatch_by_bit: branches on the bit value:
        - zero → phase3PerBitChain Symbol.zero c.
        - one  → phase3PerBitChain Symbol.one c.
        - mark/blank → halt-reject (= exit signal, propagated up
          through reject_to_accept). -/
def phase3OuterLoopBody (c : Nat) :=
  seq walkFromNCounterToPair
    (dispatch_by_bit (phase3PerBitChain Symbol.zero c)
                     (phase3PerBitChain Symbol.one c))

/-- **`phase3 c`**: the full Phase 3 of counterPrepender. Wraps
    phase3OuterLoopBody with the loop-back-on-accept + reject-to-accept
    composition.

    Behavior: from a state where Phase 2A has been completed (head at
    leftmost prepended zero, K_0 zeros already written), and Phase 3
    prelude has placed the separator mark at past-scratch:
      - Each loop iter: walk back to scratch's rightmost pair via
        walkFromNCounterToPair, process it (consume, emit x bit at
        correct position, prepend c+k+1 zeros), loop.
      - Exit when scratch is empty: walker halt-rejects, loop passes
        reject through, reject_to_accept lifts to accept.

    After phase3 completes: K = pairCode c |x| zeros prepended at
    positions -K..-1, x bits emitted at positions 0..|x|-1. -/
def phase3 (c : Nat) :=
  reject_to_accept (loop_accept_to_back (phase3OuterLoopBody c))

-- ============================================================================
-- Section 55: counterPrepender — the SMN witness
-- ============================================================================

/-- **`counterPrepender_zero`**: counterPrepender for c = 0 (no
    Phase 2A static prepend).

    Composition:
      seq phase1                        -- save x to scratch
        (seq phase3Prelude              -- place separator mark
          (phase3 0))                   -- per-pair loop emits + prepends

    After execution from initConfig x:
      - For x = []: K = pairCode 0 0 = 0. Final tape = initTape [].
      - For x non-empty: K = pairCode 0 |x| = tri(|x|). Final tape =
        ⟨[], 0, replicate (K-1) zero ++ x.map bitToSymbol⟩.

    The phase3Prelude is interposed to write the separator mark
    between scratch and the future n-counter region. This is needed
    by walkFromNCounterToPair's double-mark boundary detection. -/
def counterPrepender_zero :=
  seq phase1 (seq phase3Prelude (phase3 0))

/-- **`counterPrepender_pos c h_c`**: counterPrepender for c ≥ 1
    (includes Phase 2A static prepend).

    Composition:
      seq phase1                        -- save x to scratch
        (seq phase3Prelude              -- place separator mark
          (seq (phase2A_const c h_c)    -- prepend K_0 = c + tri(c) zeros
            (phase3 c)))                -- per-pair loop -/
def counterPrepender_pos (c : Nat) (h_c : 1 ≤ c) :=
  seq phase1
    (seq phase3Prelude
      (seq (phase2A_const c h_c) (phase3 c)))

/-- **`counterPrepender c`**: the unified SMN witness, parameterized by c.

    Branches on c: for c = 0 uses counterPrepender_zero, for c ≥ 1 uses
    counterPrepender_pos. The resulting TM has different state count
    by case (counterPrepender_zero is smaller).

    Together with M_e = Classical.choose (tmDecode e = some M_e), the
    full M_{e,c} = seq counterPrepender_e_c M_e.

    Behavior spec: for any x : BitString:
      acceptsIn M_{e,c} x N ↔ acceptsIn M_e (K_zeros ++ x) (N - prep_steps)
    where K = pairCode c |x| and prep_steps = step count of
    counterPrepender on input x.

    Step count: O((c+|x|)³). ✓ q_smn budget. -/
def counterPrepender (c : Nat) : Σ n, TM n :=
  if h_c : 1 ≤ c then
    ⟨_, counterPrepender_pos c h_c⟩
  else
    ⟨_, counterPrepender_zero⟩

-- ============================================================================
-- Section 56: writeKPlusOneZerosLeftOverwriting correctness
-- ============================================================================

/-- `writeKPlusOneZerosLeftOverwriting K` single-step at state i < K:
    writes zero at current cell, moveLeft, advances to state i+1. -/
theorem step_writeKPlusOneZerosLeftOverwriting_advance
    (K i : Nat) (h_lt : i < K) (t : Tape) :
    step (writeKPlusOneZerosLeftOverwriting K)
        { state := MachineState.running ⟨i, by omega⟩, tape := t } =
      { state := MachineState.running ⟨i + 1, by omega⟩
        tape := (t.write Symbol.zero).moveLeft } := by
  unfold step
  simp only
  show (let tr := (writeKPlusOneZerosLeftOverwriting K).transition ⟨i, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  have h_ne : i ≠ K := Nat.ne_of_lt h_lt
  show (let tr : Transition (K + 1) :=
          (if _ : i = K then
              { nextState := MachineState.halted HaltState.accept
                write := Symbol.zero
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨i + 1, by omega⟩
                write := Symbol.zero
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  rw [dif_neg h_ne]
  rfl

/-- `writeKPlusOneZerosLeftOverwriting K` single-step at state K (final):
    writes zero at current cell, stays, halt-accept. -/
theorem step_writeKPlusOneZerosLeftOverwriting_halt
    (K : Nat) (t : Tape) :
    step (writeKPlusOneZerosLeftOverwriting K)
        { state := MachineState.running ⟨K, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept
        tape := t.write Symbol.zero } := by
  unfold step
  simp only
  show (let tr := (writeKPlusOneZerosLeftOverwriting K).transition ⟨K, by omega⟩ t.read
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  show (let tr : Transition (K + 1) :=
          (if _ : K = K then
              { nextState := MachineState.halted HaltState.accept
                write := Symbol.zero
                move := Direction.stay }
            else
              { nextState := MachineState.running ⟨K + 1, by omega⟩
                write := Symbol.zero
                move := Direction.left })
        ({ state := tr.nextState
           tape := applyMove (t.write tr.write) tr.move } : Config (K + 1))) = _
  rw [dif_pos rfl]
  rfl

/-- **Multi-step accept for writeKPlusOneZerosLeftOverwriting**
    (parameterized by remaining steps). If from state `i` we have
    `K - i + 1 = r + 1` remaining steps to halt, then after `r + 1`
    steps the TM halt-accepts. -/
theorem writeKPlusOneZerosLeftOverwriting_accepts_remaining (K : Nat) :
    ∀ (r : Nat) (i : Nat) (_h_eq : i + r = K) (t : Tape),
      (steps (writeKPlusOneZerosLeftOverwriting K)
          { state := MachineState.running ⟨i, by omega⟩, tape := t }
          (r + 1)).state = MachineState.halted HaltState.accept := by
  intro r
  induction r with
  | zero =>
      intro i h_eq t
      have h_i : i = K := by omega
      have h_state_eq :
          (⟨MachineState.running ⟨i, by omega⟩, t⟩ : Config (K+1)) =
          (⟨MachineState.running ⟨K, by omega⟩, t⟩ : Config (K+1)) := by
        congr 1
        congr 1
        apply Fin.ext
        exact h_i
      show (steps (writeKPlusOneZerosLeftOverwriting K)
              { state := MachineState.running ⟨i, by omega⟩, tape := t } 1).state =
            MachineState.halted HaltState.accept
      rw [h_state_eq]
      show (step (writeKPlusOneZerosLeftOverwriting K)
              { state := MachineState.running ⟨K, by omega⟩, tape := t }).state =
            MachineState.halted HaltState.accept
      rw [step_writeKPlusOneZerosLeftOverwriting_halt K t]
  | succ k ih =>
      intro i h_eq t
      have h_lt : i < K := by omega
      have h_step1 := step_writeKPlusOneZerosLeftOverwriting_advance K i h_lt t
      have h_eq_next : (i + 1) + k = K := by omega
      have h_ih := ih (i + 1) h_eq_next ((t.write Symbol.zero).moveLeft)
      show (steps (writeKPlusOneZerosLeftOverwriting K)
              { state := MachineState.running ⟨i, by omega⟩, tape := t }
              (k + 1 + 1)).state = MachineState.halted HaltState.accept
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, steps_add]
      show (steps (writeKPlusOneZerosLeftOverwriting K)
              (step (writeKPlusOneZerosLeftOverwriting K)
                ⟨MachineState.running ⟨i, by omega⟩, t⟩)
              (k + 1)).state = _
      rw [h_step1]
      exact h_ih

/-- **Initial-config form:** `writeKPlusOneZerosLeftOverwriting K` halts
    on every input in `K + 1` steps. -/
theorem writeKPlusOneZerosLeftOverwriting_accepts (K : Nat) (x : BitString) :
    (steps (writeKPlusOneZerosLeftOverwriting K)
        (initConfig (writeKPlusOneZerosLeftOverwriting K) x)
        (K + 1)).state = MachineState.halted HaltState.accept := by
  show (steps (writeKPlusOneZerosLeftOverwriting K)
          { state := MachineState.running ⟨0, by omega⟩
            tape := initTape x }
          (K + 1)).state = MachineState.halted HaltState.accept
  exact writeKPlusOneZerosLeftOverwriting_accepts_remaining K K 0 (by omega)
    (initTape x)

/-- **Acceptance via the `acceptsIn` predicate** for
    `writeKPlusOneZerosLeftOverwriting`. -/
theorem writeKPlusOneZerosLeftOverwriting_acceptsIn
    (K : Nat) (x : BitString) :
    acceptsIn (writeKPlusOneZerosLeftOverwriting K) x (K + 1) :=
  ⟨K + 1, Nat.le_refl _, writeKPlusOneZerosLeftOverwriting_accepts K x⟩

-- ============================================================================
-- Section 57: Sub-gadget accept proofs (derived from existing lemmas)
-- ============================================================================

/-- `consumeScratchPair` halt-accepts in 2 steps on any input — directly
    inherited from `writePairAndHalt_accepts`. -/
theorem consumeScratchPair_accepts (x : BitString) :
    acceptsIn consumeScratchPair x 2 :=
  writePairAndHalt_accepts Symbol.blank Symbol.blank x

/-- `emitBitAtEmitPosition v` halt-accepts in 1 step on any input —
    direct from `writeAndHalt_accepts`. -/
theorem emitBitAtEmitPosition_accepts (v : Symbol) (x : BitString) :
    (steps (emitBitAtEmitPosition v) (initConfig (emitBitAtEmitPosition v) x) 1).state =
      MachineState.halted HaltState.accept :=
  writeAndHalt_accepts v Direction.stay x

/-- `writeSeparatorMark` halt-accepts in 1 step on any input — direct
    from `writeAndHalt_accepts`. -/
theorem writeSeparatorMark_accepts (x : BitString) :
    (steps writeSeparatorMark (initConfig writeSeparatorMark x) 1).state =
      MachineState.halted HaltState.accept :=
  writeAndHalt_accepts Symbol.mark Direction.stay x

/-- `initTape x` never has Symbol.mark at the head. Used by Symbol.mark-
    dispatched gadgets to conclude they don't trigger the mark case from
    `initConfig`. -/
theorem initTape_head_ne_mark (x : BitString) :
    (initTape x).head ≠ Symbol.mark := by
  cases x with
  | nil =>
      show Symbol.blank ≠ Symbol.mark
      intro h; cases h
  | cons b _ =>
      show bitToSymbol b ≠ Symbol.mark
      cases b <;> (intro h; cases h)

/-- `walkRightSkippingMarks` halt-accepts in 1 step from initConfig on
    any BitString (since the initial head is never Symbol.mark). -/
theorem walkRightSkippingMarks_accepts (x : BitString) :
    (steps walkRightSkippingMarks (initConfig walkRightSkippingMarks x) 1).state =
      MachineState.halted HaltState.accept := by
  show (step walkRightSkippingMarks
          { state := MachineState.running ⟨0, by omega⟩
            tape := initTape x }).state =
        MachineState.halted HaltState.accept
  exact congrArg Config.state
    (step_walkRightSkippingMarks_nonmark (initTape x)
      (initTape_head_ne_mark x))

/-- `walkLeftSkippingMarks` halt-accepts in 1 step from initConfig on
    any BitString. -/
theorem walkLeftSkippingMarks_accepts (x : BitString) :
    (steps walkLeftSkippingMarks (initConfig walkLeftSkippingMarks x) 1).state =
      MachineState.halted HaltState.accept := by
  show (step walkLeftSkippingMarks
          { state := MachineState.running ⟨0, by omega⟩
            tape := initTape x }).state =
        MachineState.halted HaltState.accept
  exact congrArg Config.state
    (step_walkLeftSkippingMarks_nonmark (initTape x)
      (initTape_head_ne_mark x))

/-- `appendOneToCounter` halt-accepts on any BitString in `|x| + 2`
    steps. This is `writeAfterX Symbol.one` by definition. -/
theorem appendOneToCounter_accepts (x : BitString) :
    acceptsIn appendOneToCounter x (x.length + 2) :=
  writeAfterX_accepts Symbol.one x

/-- `walkToLeftmostPrependedZero` accepts on x = [] in 2 steps. -/
theorem walkToLeftmostPrependedZero_accepts_empty :
    acceptsIn walkToLeftmostPrependedZero ([] : BitString) 2 := by
  show acceptsIn (seq walkLeftToBlank moveRightOnce) [] 2
  show acceptsIn (seq walkLeftToBlank moveRightOnce) [] (0 + 1 + 1)
  refine seq_acceptsIn_of_chain
    walkLeftToBlank moveRightOnce
    [] 0 ?_ ?_ 1 ?_
  · intro i hi
    have h_i : i = 0 := Nat.eq_zero_of_le_zero hi
    subst h_i
    exact ⟨⟨0, by omega⟩, rfl⟩
  · -- walkLeftToBlank accepts at step 1 from initConfig []
    -- (initTape [] = ⟨[], blank, []⟩; head blank, halt immediately).
    show (steps walkLeftToBlank (initConfig walkLeftToBlank []) 1).state =
          MachineState.halted HaltState.accept
    show (step walkLeftToBlank
            { state := MachineState.running ⟨0, by omega⟩
              tape := initTape [] }).state =
          MachineState.halted HaltState.accept
    have h_init : initTape ([] : BitString) = ⟨[], Symbol.blank, []⟩ := rfl
    rw [h_init]
    exact congrArg Config.state
      (step_walkLeftToBlank_blank ⟨[], Symbol.blank, []⟩ rfl)
  · -- moveRightOnce accepts in 1 step from the chained tape.
    refine ⟨1, Nat.le_refl _, ?_⟩
    show (step moveRightOnce
            ⟨MachineState.running ⟨0, by omega⟩,
              (steps walkLeftToBlank (initConfig walkLeftToBlank ([] : BitString))
                1).tape⟩).state =
          MachineState.halted HaltState.accept
    rw [step_moveRightOnce]

/-- `walkToLeftmostPrependedZero` accepts on non-empty x in 3 steps:
    - Step 1: walkLeftToBlank state 0, head bitToSymbol b (non-blank),
      move left. Head at -1 (blank, off original tape).
    - Step 2: walkLeftToBlank state 0, head blank, halt.
    - Step 3: chained moveRightOnce, head at 0 (= bitToSymbol b).
    Total: 2 + 1 = 3 steps. -/
theorem walkToLeftmostPrependedZero_accepts_nonempty
    (b : PNP.Strings.Bit) (rest : BitString) :
    acceptsIn walkToLeftmostPrependedZero (b :: rest) 3 := by
  show acceptsIn (seq walkLeftToBlank moveRightOnce) (b :: rest) 3
  show acceptsIn (seq walkLeftToBlank moveRightOnce) (b :: rest) (1 + 1 + 1)
  refine seq_acceptsIn_of_chain
    walkLeftToBlank moveRightOnce
    (b :: rest) 1 ?_ ?_ 1 ?_
  · -- h_run: ∀ i ≤ 1, running at state 0.
    intro i hi
    refine ⟨⟨0, by omega⟩, ?_⟩
    rcases Nat.lt_or_ge i 1 with h | h
    · have h_i : i = 0 := by omega
      subst h_i
      rfl
    · have h_i : i = 1 := by omega
      subst h_i
      -- After 1 step from initConfig: head non-blank, walkLeftToBlank
      -- moves left, stays at state 0.
      show (step walkLeftToBlank
              (initConfig walkLeftToBlank (b :: rest))).state =
            MachineState.running ⟨0, by omega⟩
      show (step walkLeftToBlank
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨[], bitToSymbol b, rest.map bitToSymbol⟩⟩).state =
            MachineState.running ⟨0, by omega⟩
      rw [step_walkLeftToBlank_nonblank
            ⟨[], bitToSymbol b, rest.map bitToSymbol⟩
            (bitToSymbol_ne_blank b)]
  · -- walkLeftToBlank halts at step 2.
    exact walkLeftToBlank_acceptsAt_bitstring_nonempty b rest
  · -- moveRightOnce in 1 step.
    refine ⟨1, Nat.le_refl _, ?_⟩
    show (step moveRightOnce
            ⟨MachineState.running ⟨0, by omega⟩,
              (steps walkLeftToBlank
                (initConfig walkLeftToBlank (b :: rest)) 2).tape⟩).state =
          MachineState.halted HaltState.accept
    rw [step_moveRightOnce]

-- ============================================================================
-- Section 58: counterPrepender REDESIGN (Phase 2/3), #eval-verified 2026-05-29
--
-- Replaces the old (broken) phase2A/phase3 gadgets. Produces, from
-- `initConfig x`, a tape `TapeEquiv` to `initTape (replicate (pairCode c
-- |x|) false ++ x)` = `0^K · x`, head at the leftmost zero. Design +
-- verification: doc/plan/WTF/21_phase23_redesign.md. The construction is
-- assembled entirely from already-proven primitives + 6 small new TMs
-- below; correctness proofs are built bottom-up after these defs.
-- ============================================================================

/-- New left/right-landmark primitive: walk until reading `mark`. -/
def walkLeftToMark : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.mark => { nextState := MachineState.halted HaltState.accept,
                       write := Symbol.mark, move := Direction.stay }
    | s => { nextState := MachineState.running ⟨0, by omega⟩, write := s, move := Direction.left }

/-- Walk right until reading `mark`. -/
def walkRightToMark : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.mark => { nextState := MachineState.halted HaltState.accept,
                       write := Symbol.mark, move := Direction.stay }
    | s => { nextState := MachineState.running ⟨0, by omega⟩, write := s, move := Direction.right }

/-- Walk right skipping `blank`/`zero`, halting on `one` (a counter unit)
    or `mark` (the boundary). -/
def walkRightToOne : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ r => match r with
    | Symbol.one  => { nextState := MachineState.halted HaltState.accept,
                       write := Symbol.one, move := Direction.stay }
    | Symbol.mark => { nextState := MachineState.halted HaltState.accept,
                       write := Symbol.mark, move := Direction.stay }
    | s => { nextState := MachineState.running ⟨0, by omega⟩, write := s, move := Direction.right }

/-- 2-state parity sweep: from the rightmost cell of the `B^{2n}` gap, sweep
    LEFT writing `one` on every-other blank, halting at the `mark` (delim).
    Leaves exactly `n` ones (counts the gap length / 2). -/
def sweepGap : TM 2 where
  start := ⟨0, by omega⟩
  transition := fun q r => if q.val = 0 then (match r with
    | Symbol.blank => { nextState := MachineState.running ⟨1, by omega⟩,
                        write := Symbol.one, move := Direction.left }
    | _ => { nextState := MachineState.halted HaltState.accept, write := r, move := Direction.stay })
    else (match r with
    | Symbol.blank => { nextState := MachineState.running ⟨0, by omega⟩,
                        write := Symbol.blank, move := Direction.left }
    | _ => { nextState := MachineState.halted HaltState.accept, write := r, move := Direction.stay })

/-- 2-state reset-decrement: from the first gap cell sweep RIGHT, turning the
    first `zero` (a flipped/counted unit) into `blank` (consume one) and the
    rest of the `zero`s back into `one` (reset), halting at `mark`. -/
def resetDecrement : TM 2 where
  start := ⟨0, by omega⟩
  transition := fun q r => if q.val = 0 then (match r with
    | Symbol.zero  => { nextState := MachineState.running ⟨1, by omega⟩,
                        write := Symbol.blank, move := Direction.right }
    | Symbol.blank => { nextState := MachineState.running ⟨0, by omega⟩,
                        write := Symbol.blank, move := Direction.right }
    | _ => { nextState := MachineState.halted HaltState.accept, write := r, move := Direction.stay })
    else (match r with
    | Symbol.zero  => { nextState := MachineState.running ⟨1, by omega⟩,
                        write := Symbol.one, move := Direction.right }
    | Symbol.blank => { nextState := MachineState.running ⟨1, by omega⟩,
                        write := Symbol.blank, move := Direction.right }
    | _ => { nextState := MachineState.halted HaltState.accept, write := r, move := Direction.stay })

/-- `(c+1)`-state: write `c` ones (moving right) then a `mark`, halting.
    Used to grow the gap counter from `n` to `c+n` (seeds the +c). -/
def addCOnes (c : Nat) : TM (c + 1) where
  start := ⟨0, by omega⟩
  transition := fun q _ => if _h : q.val = c then
      { nextState := MachineState.halted HaltState.accept, write := Symbol.mark, move := Direction.stay }
    else { nextState := MachineState.running ⟨q.val + 1, by have := q.isLt; omega⟩,
           write := Symbol.one, move := Direction.right }

/-- Phase 3a body for bit `v`: consume the leftmost scratch pair, walk back
    to the delim, emit `v` at the rightmost x-region blank, advance to the
    next scratch bit / end-mark. -/
def p3aBody (v : Symbol) :=
  seq consumeScratchPair (seq walkLeftToNonblank (seq walkLeftToBlank
    (seq (writeAndHalt v Direction.stay) (seq walkRightToBlank walkRightToNonblank))))

/-- Phase 3a loop: reconstruct x in order from the scratch (dispatch on
    bit=process / mark=exit). -/
def p3aLoop := loop_with_exit (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark

/-- Phase 3a prelude: from the phase1 sentinel, place the end-mark past the
    scratch and land on the leftmost scratch bit. -/
def p3aPrelude := seq moveRightOnce (seq walkRightToNonblank (seq moveRightOnce
  (seq walkRightToBlank (seq (writeAndHalt Symbol.mark Direction.stay)
    (seq walkLeftToBlank (seq moveRightOnce moveRightOnce))))))

/-- Phase 3a: `phase1` then reconstruct x in order. Output layout
    `M_s · x · M_d · B^{2n} · M_e`. -/
def phase3a := seq phase1 (seq p3aPrelude p3aLoop)

/-- After 3a, position at the rightmost gap cell and parity-sweep ⇒ `n` ones
    in the gap (the counter). -/
def phase3b1 := seq phase3a (seq moveLeftOnce sweepGap)

/-- Round-trip: from a gap cell, navigate far-left and prepend ONE zero left
    of the sentinel, returning to the delim. -/
def rtPrepend := seq walkLeftToMark (seq moveLeftOnce (seq walkLeftToMark
  (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 1)
    (seq walkRightToMark (seq moveRightOnce walkRightToMark)))))))

/-- Inner-loop body: flip a counter unit `one`→`zero`, prepend one zero
    far-left, advance to the next unit / boundary. -/
def innerBody := seq (writeAndHalt Symbol.zero Direction.stay) (seq rtPrepend (seq moveRightOnce walkRightToOne))

/-- Inner loop: prepends (current counter value) zeros, flipping each unit. -/
def innerLoop := loop_with_exit innerBody Symbol.mark

/-- Seed the counter to `c+n`: from the delim, walk to the end-mark and
    write `c` ones + a fresh end-mark. -/
def seedC (c : Nat) := seq (seq moveRightOnce walkRightToMark) (addCOnes c)

/-- Outer (triangular) loop body. The leading `walkRightToOne` makes the
    body's start state distinct from `innerLoop.start`, so the outer
    `loop_with_exit` does not intercept the inner loop's `mark` exit. -/
def outerBody := seq walkRightToOne (seq innerLoop (seq moveLeftOnce
  (seq walkLeftToMark (seq moveRightOnce (seq resetDecrement
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))))))

/-- Outer loop: repeats `innerLoop` + `resetDecrement`, summing to
    `tri(c+n)` prepended zeros. -/
def outerLoop := loop_with_exit outerBody Symbol.mark

/-- Final cleanup: overwrite the sentinel as a zero, blank the delim/end-mark,
    prepend the static `c` zeros, blank the one extra leftmost zero, and
    position the head at the leftmost zero. Net zeros = `tri(c+n)+c = K`. -/
def staticAndCleanup (c : Nat) :=
  seq moveLeftOnce (seq walkLeftToMark (seq moveLeftOnce (seq walkLeftToMark
    (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
      (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
        (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
          (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros c)
            (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce)))))))))))))

/-- **`counterPrependerCore c`**: the full redesigned counter-prepender as a
    single `TM _`. On `initConfig x` it halts-accept with a tape `TapeEquiv`
    to `initTape (replicate (pairCode c |x|) false ++ x)`. -/
def counterPrependerCore (c : Nat) := seq phase3b1 (seq (seedC c)
  (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
    (seq walkRightToOne (seq outerLoop (staticAndCleanup c)))))))

-- ============================================================================
-- Section 59: single-step lemmas for the new primitives
-- ============================================================================

/-- `walkLeftToMark` at `mark`: halt-accept, stay. -/
theorem step_walkLeftToMark_mark (t : Tape) (h : t.head = Symbol.mark) :
    step walkLeftToMark { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := walkLeftToMark.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 1) = _
  have h_write : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- `walkLeftToMark` at a non-mark: move left, stay in state. -/
theorem step_walkLeftToMark_nonmark (t : Tape) (h : t.head ≠ Symbol.mark) :
    step walkLeftToMark { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveLeft } := by
  unfold step; simp only
  cases h_head : t.head with
  | mark => exact absurd h_head h
  | zero =>
      show (let tr := walkLeftToMark.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩,
              tape := applyMove (t.write Symbol.zero) Direction.left } : Config 1) = _
      have h_write : t.write Symbol.zero = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkLeftToMark.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩,
              tape := applyMove (t.write Symbol.one) Direction.left } : Config 1) = _
      have h_write : t.write Symbol.one = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | blank =>
      show (let tr := walkLeftToMark.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.blank from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩,
              tape := applyMove (t.write Symbol.blank) Direction.left } : Config 1) = _
      have h_write : t.write Symbol.blank = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl

/-- `walkRightToMark` at `mark`: halt-accept, stay. -/
theorem step_walkRightToMark_mark (t : Tape) (h : t.head = Symbol.mark) :
    step walkRightToMark { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := walkRightToMark.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 1) = _
  have h_write : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- `walkRightToMark` at a non-mark: move right, stay in state. -/
theorem step_walkRightToMark_nonmark (t : Tape) (h : t.head ≠ Symbol.mark) :
    step walkRightToMark { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  unfold step; simp only
  cases h_head : t.head with
  | mark => exact absurd h_head h
  | zero =>
      show (let tr := walkRightToMark.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.zero from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩,
              tape := applyMove (t.write Symbol.zero) Direction.right } : Config 1) = _
      have h_write : t.write Symbol.zero = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | one =>
      show (let tr := walkRightToMark.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.one from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩,
              tape := applyMove (t.write Symbol.one) Direction.right } : Config 1) = _
      have h_write : t.write Symbol.one = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl
  | blank =>
      show (let tr := walkRightToMark.transition ⟨0, by omega⟩ t.read
            ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
      rw [show t.read = Symbol.blank from h_head]
      show ({ state := MachineState.running ⟨0, by omega⟩,
              tape := applyMove (t.write Symbol.blank) Direction.right } : Config 1) = _
      have h_write : t.write Symbol.blank = t := by rw [← h_head]; exact Tape.write_read t
      rw [h_write]; rfl

/-- `walkRightToOne` at `one`: halt-accept, stay. -/
theorem step_walkRightToOne_one (t : Tape) (h : t.head = Symbol.one) :
    step walkRightToOne { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := walkRightToOne.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.one from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.one) Direction.stay } : Config 1) = _
  have h_write : t.write Symbol.one = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- `walkRightToOne` at `mark`: halt-accept, stay. -/
theorem step_walkRightToOne_mark (t : Tape) (h : t.head = Symbol.mark) :
    step walkRightToOne { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := walkRightToOne.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 1) = _
  have h_write : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- `walkRightToOne` at `blank`: move right, stay in state. -/
theorem step_walkRightToOne_blank (t : Tape) (h : t.head = Symbol.blank) :
    step walkRightToOne { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  unfold step; simp only
  show (let tr := walkRightToOne.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨0, by omega⟩,
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 1) = _
  have h_write : t.write Symbol.blank = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- `walkRightToOne` at `zero`: move right, stay in state. -/
theorem step_walkRightToOne_zero (t : Tape) (h : t.head = Symbol.zero) :
    step walkRightToOne { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  unfold step; simp only
  show (let tr := walkRightToOne.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 1)) = _
  rw [show t.read = Symbol.zero from h]
  show ({ state := MachineState.running ⟨0, by omega⟩,
          tape := applyMove (t.write Symbol.zero) Direction.right } : Config 1) = _
  have h_write : t.write Symbol.zero = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

-- ============================================================================
-- Section 60: multi-step tape post-conditions for walk-to-mark
-- ============================================================================

/-- **Tape post-condition for `walkRightToMark`.** From a head `h` followed
    by non-mark cells `pre` and then a `mark`, after `pre.length + 2` steps
    the head lands on that mark, with the traversed cells (`h` then `pre`)
    pushed onto the left in reverse. -/
theorem walkRightToMark_tape_at :
    ∀ (pre : List Symbol) (left : List Symbol) (h : Symbol) (rest : List Symbol),
      h ≠ Symbol.mark → (∀ s ∈ pre, s ≠ Symbol.mark) →
      (steps walkRightToMark
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ Symbol.mark :: rest⟩⟩
          (pre.length + 2)).tape =
        ⟨pre.reverse ++ h :: left, Symbol.mark, rest⟩ := by
  intro pre
  induction pre with
  | nil =>
      intro left h rest h_h _
      show (steps walkRightToMark
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, Symbol.mark :: rest⟩⟩ 2).tape = _
      rw [show (2 : Nat) = 1 + 1 from rfl, steps_add]
      change (steps walkRightToMark
                (step walkRightToMark
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, Symbol.mark :: rest⟩⟩) 1).tape = _
      rw [step_walkRightToMark_nonmark ⟨left, h, Symbol.mark :: rest⟩ h_h]
      have hmR : (⟨left, h, Symbol.mark :: rest⟩ : Tape).moveRight =
          ⟨h :: left, Symbol.mark, rest⟩ := by simp [Tape.moveRight]
      rw [hmR]
      change (step walkRightToMark
                ⟨MachineState.running ⟨0, by omega⟩, ⟨h :: left, Symbol.mark, rest⟩⟩).tape = _
      rw [step_walkRightToMark_mark ⟨h :: left, Symbol.mark, rest⟩ rfl]
      simp
  | cons p ps ih =>
      intro left h rest h_h h_pre
      have hp : p ≠ Symbol.mark := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s ≠ Symbol.mark := fun s hs => h_pre s (by simp [hs])
      show (steps walkRightToMark
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨left, h, (p :: ps) ++ Symbol.mark :: rest⟩⟩ (ps.length + 1 + 2)).tape = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change (steps walkRightToMark
                (step walkRightToMark
                  ⟨MachineState.running ⟨0, by omega⟩,
                    ⟨left, h, p :: (ps ++ Symbol.mark :: rest)⟩⟩) (ps.length + 2)).tape = _
      rw [step_walkRightToMark_nonmark ⟨left, h, p :: (ps ++ Symbol.mark :: rest)⟩ h_h]
      have hmR : (⟨left, h, p :: (ps ++ Symbol.mark :: rest)⟩ : Tape).moveRight =
          ⟨h :: left, p, ps ++ Symbol.mark :: rest⟩ := by simp [Tape.moveRight]
      rw [hmR, ih (h :: left) p rest hp hps]
      show (⟨ps.reverse ++ p :: h :: left, Symbol.mark, rest⟩ : Tape) = _
      rw [List.reverse_cons]
      simp [List.append_assoc]

/-- **`walkRightToMark` halt-accepts** after `pre.length + 2` steps. -/
theorem walkRightToMark_acceptsAt :
    ∀ (pre : List Symbol) (left : List Symbol) (h : Symbol) (rest : List Symbol),
      h ≠ Symbol.mark → (∀ s ∈ pre, s ≠ Symbol.mark) →
      (steps walkRightToMark
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ Symbol.mark :: rest⟩⟩
          (pre.length + 2)).state = MachineState.halted HaltState.accept := by
  intro pre
  induction pre with
  | nil =>
      intro left h rest h_h _
      show (steps walkRightToMark
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, Symbol.mark :: rest⟩⟩ 2).state = _
      rw [show (2 : Nat) = 1 + 1 from rfl, steps_add]
      change (steps walkRightToMark
                (step walkRightToMark
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, Symbol.mark :: rest⟩⟩) 1).state = _
      rw [step_walkRightToMark_nonmark ⟨left, h, Symbol.mark :: rest⟩ h_h]
      have hmR : (⟨left, h, Symbol.mark :: rest⟩ : Tape).moveRight =
          ⟨h :: left, Symbol.mark, rest⟩ := by simp [Tape.moveRight]
      rw [hmR]
      exact congrArg Config.state
        (step_walkRightToMark_mark ⟨h :: left, Symbol.mark, rest⟩ rfl)
  | cons p ps ih =>
      intro left h rest h_h h_pre
      have hp : p ≠ Symbol.mark := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s ≠ Symbol.mark := fun s hs => h_pre s (by simp [hs])
      show (steps walkRightToMark
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨left, h, (p :: ps) ++ Symbol.mark :: rest⟩⟩ (ps.length + 1 + 2)).state = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change (steps walkRightToMark
                (step walkRightToMark
                  ⟨MachineState.running ⟨0, by omega⟩,
                    ⟨left, h, p :: (ps ++ Symbol.mark :: rest)⟩⟩) (ps.length + 2)).state = _
      rw [step_walkRightToMark_nonmark ⟨left, h, p :: (ps ++ Symbol.mark :: rest)⟩ h_h]
      have hmR : (⟨left, h, p :: (ps ++ Symbol.mark :: rest)⟩ : Tape).moveRight =
          ⟨h :: left, p, ps ++ Symbol.mark :: rest⟩ := by simp [Tape.moveRight]
      rw [hmR]
      exact ih (h :: left) p rest hp hps

/-- **`walkRightToMark` is still running** for any `i ≤ pre.length + 1`
    (before reaching the mark). -/
theorem walkRightToMark_running_at (i : Nat) :
    ∀ (left : List Symbol) (pre : List Symbol) (h : Symbol) (rest : List Symbol),
      h ≠ Symbol.mark → (∀ s ∈ pre, s ≠ Symbol.mark) →
      i ≤ pre.length + 1 →
      (steps walkRightToMark
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ Symbol.mark :: rest⟩⟩
          i).state = MachineState.running ⟨0, by omega⟩ := by
  induction i with
  | zero => intros; rfl
  | succ k ih =>
      intro left pre h rest h_h h_pre h_le
      rw [show k + 1 = 1 + k from by omega, steps_add]
      change (steps walkRightToMark
                (step walkRightToMark
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ Symbol.mark :: rest⟩⟩) k).state = _
      rw [step_walkRightToMark_nonmark ⟨left, h, pre ++ Symbol.mark :: rest⟩ h_h]
      cases pre with
      | nil =>
          have h_k : k = 0 := by simpa using h_le
          subst h_k
          have hmR : (⟨left, h, [] ++ Symbol.mark :: rest⟩ : Tape).moveRight =
              ⟨h :: left, Symbol.mark, rest⟩ := by simp [Tape.moveRight]
          rw [hmR]; rfl
      | cons p ps =>
          have hp : p ≠ Symbol.mark := h_pre p (by simp)
          have hps : ∀ s ∈ ps, s ≠ Symbol.mark := fun s hs => h_pre s (by simp [hs])
          have hmR : (⟨left, h, (p :: ps) ++ Symbol.mark :: rest⟩ : Tape).moveRight =
              ⟨h :: left, p, ps ++ Symbol.mark :: rest⟩ := by simp [Tape.moveRight]
          rw [hmR]
          exact ih (h :: left) ps p rest hp hps (by simp at h_le ⊢; omega)

/-- **Tape post-condition for `walkLeftToMark`** (mirror of
    `walkRightToMark_tape_at`). -/
theorem walkLeftToMark_tape_at :
    ∀ (pre : List Symbol) (right : List Symbol) (h : Symbol) (rest : List Symbol),
      h ≠ Symbol.mark → (∀ s ∈ pre, s ≠ Symbol.mark) →
      (steps walkLeftToMark
          ⟨MachineState.running ⟨0, by omega⟩, ⟨pre ++ Symbol.mark :: rest, h, right⟩⟩
          (pre.length + 2)).tape =
        ⟨rest, Symbol.mark, pre.reverse ++ h :: right⟩ := by
  intro pre
  induction pre with
  | nil =>
      intro right h rest h_h _
      show (steps walkLeftToMark
              ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.mark :: rest, h, right⟩⟩ 2).tape = _
      rw [show (2 : Nat) = 1 + 1 from rfl, steps_add]
      change (steps walkLeftToMark
                (step walkLeftToMark
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.mark :: rest, h, right⟩⟩) 1).tape = _
      rw [step_walkLeftToMark_nonmark ⟨Symbol.mark :: rest, h, right⟩ h_h]
      have hmL : (⟨Symbol.mark :: rest, h, right⟩ : Tape).moveLeft =
          ⟨rest, Symbol.mark, h :: right⟩ := by simp [Tape.moveLeft]
      rw [hmL]
      change (step walkLeftToMark
                ⟨MachineState.running ⟨0, by omega⟩, ⟨rest, Symbol.mark, h :: right⟩⟩).tape = _
      rw [step_walkLeftToMark_mark ⟨rest, Symbol.mark, h :: right⟩ rfl]
      simp
  | cons p ps ih =>
      intro right h rest h_h h_pre
      have hp : p ≠ Symbol.mark := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s ≠ Symbol.mark := fun s hs => h_pre s (by simp [hs])
      show (steps walkLeftToMark
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨(p :: ps) ++ Symbol.mark :: rest, h, right⟩⟩ (ps.length + 1 + 2)).tape = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change (steps walkLeftToMark
                (step walkLeftToMark
                  ⟨MachineState.running ⟨0, by omega⟩,
                    ⟨p :: (ps ++ Symbol.mark :: rest), h, right⟩⟩) (ps.length + 2)).tape = _
      rw [step_walkLeftToMark_nonmark ⟨p :: (ps ++ Symbol.mark :: rest), h, right⟩ h_h]
      have hmL : (⟨p :: (ps ++ Symbol.mark :: rest), h, right⟩ : Tape).moveLeft =
          ⟨ps ++ Symbol.mark :: rest, p, h :: right⟩ := by simp [Tape.moveLeft]
      rw [hmL, ih (h :: right) p rest hp hps]
      show (⟨rest, Symbol.mark, ps.reverse ++ p :: h :: right⟩ : Tape) = _
      rw [List.reverse_cons]
      simp [List.append_assoc]

/-- **`walkLeftToMark` halt-accepts** after `pre.length + 2` steps. -/
theorem walkLeftToMark_acceptsAt :
    ∀ (pre : List Symbol) (right : List Symbol) (h : Symbol) (rest : List Symbol),
      h ≠ Symbol.mark → (∀ s ∈ pre, s ≠ Symbol.mark) →
      (steps walkLeftToMark
          ⟨MachineState.running ⟨0, by omega⟩, ⟨pre ++ Symbol.mark :: rest, h, right⟩⟩
          (pre.length + 2)).state = MachineState.halted HaltState.accept := by
  intro pre
  induction pre with
  | nil =>
      intro right h rest h_h _
      show (steps walkLeftToMark
              ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.mark :: rest, h, right⟩⟩ 2).state = _
      rw [show (2 : Nat) = 1 + 1 from rfl, steps_add]
      change (steps walkLeftToMark
                (step walkLeftToMark
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.mark :: rest, h, right⟩⟩) 1).state = _
      rw [step_walkLeftToMark_nonmark ⟨Symbol.mark :: rest, h, right⟩ h_h]
      have hmL : (⟨Symbol.mark :: rest, h, right⟩ : Tape).moveLeft =
          ⟨rest, Symbol.mark, h :: right⟩ := by simp [Tape.moveLeft]
      rw [hmL]
      exact congrArg Config.state
        (step_walkLeftToMark_mark ⟨rest, Symbol.mark, h :: right⟩ rfl)
  | cons p ps ih =>
      intro right h rest h_h h_pre
      have hp : p ≠ Symbol.mark := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s ≠ Symbol.mark := fun s hs => h_pre s (by simp [hs])
      show (steps walkLeftToMark
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨(p :: ps) ++ Symbol.mark :: rest, h, right⟩⟩ (ps.length + 1 + 2)).state = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change (steps walkLeftToMark
                (step walkLeftToMark
                  ⟨MachineState.running ⟨0, by omega⟩,
                    ⟨p :: (ps ++ Symbol.mark :: rest), h, right⟩⟩) (ps.length + 2)).state = _
      rw [step_walkLeftToMark_nonmark ⟨p :: (ps ++ Symbol.mark :: rest), h, right⟩ h_h]
      have hmL : (⟨p :: (ps ++ Symbol.mark :: rest), h, right⟩ : Tape).moveLeft =
          ⟨ps ++ Symbol.mark :: rest, p, h :: right⟩ := by simp [Tape.moveLeft]
      rw [hmL]
      exact ih (h :: right) p rest hp hps

/-- **`walkLeftToMark` is still running** for any `i ≤ pre.length + 1`. -/
theorem walkLeftToMark_running_at (i : Nat) :
    ∀ (right : List Symbol) (pre : List Symbol) (h : Symbol) (rest : List Symbol),
      h ≠ Symbol.mark → (∀ s ∈ pre, s ≠ Symbol.mark) →
      i ≤ pre.length + 1 →
      (steps walkLeftToMark
          ⟨MachineState.running ⟨0, by omega⟩, ⟨pre ++ Symbol.mark :: rest, h, right⟩⟩
          i).state = MachineState.running ⟨0, by omega⟩ := by
  induction i with
  | zero => intros; rfl
  | succ k ih =>
      intro right pre h rest h_h h_pre h_le
      rw [show k + 1 = 1 + k from by omega, steps_add]
      change (steps walkLeftToMark
                (step walkLeftToMark
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨pre ++ Symbol.mark :: rest, h, right⟩⟩) k).state = _
      rw [step_walkLeftToMark_nonmark ⟨pre ++ Symbol.mark :: rest, h, right⟩ h_h]
      cases pre with
      | nil =>
          have h_k : k = 0 := by simpa using h_le
          subst h_k
          have hmL : (⟨[] ++ Symbol.mark :: rest, h, right⟩ : Tape).moveLeft =
              ⟨rest, Symbol.mark, h :: right⟩ := by simp [Tape.moveLeft]
          rw [hmL]; rfl
      | cons p ps =>
          have hp : p ≠ Symbol.mark := h_pre p (by simp)
          have hps : ∀ s ∈ ps, s ≠ Symbol.mark := fun s hs => h_pre s (by simp [hs])
          have hmL : (⟨(p :: ps) ++ Symbol.mark :: rest, h, right⟩ : Tape).moveLeft =
              ⟨ps ++ Symbol.mark :: rest, p, h :: right⟩ := by simp [Tape.moveLeft]
          rw [hmL]
          exact ih (h :: right) ps p rest hp hps (by simp at h_le ⊢; omega)

-- ============================================================================
-- Section 61: walkRightToOne multi-step toolkit
-- ============================================================================

/-- `walkRightToOne` at a crossable cell (`blank` or `zero`): move right. -/
theorem step_walkRightToOne_cross (t : Tape) (h : t.head = Symbol.blank ∨ t.head = Symbol.zero) :
    step walkRightToOne { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  cases h with
  | inl h => exact step_walkRightToOne_blank t h
  | inr h => exact step_walkRightToOne_zero t h

/-- `walkRightToOne` at a stop cell (`one` or `mark`): halt-accept. -/
theorem step_walkRightToOne_stop (t : Tape) (h : t.head = Symbol.one ∨ t.head = Symbol.mark) :
    step walkRightToOne { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  cases h with
  | inl h => exact step_walkRightToOne_one t h
  | inr h => exact step_walkRightToOne_mark t h

/-- **Tape post-condition for `walkRightToOne`.** Crossing `blank`/`zero`
    cells `pre` from head `h` (also crossable), the head lands on the first
    `stop ∈ {one, mark}`. -/
theorem walkRightToOne_tape_at :
    ∀ (pre : List Symbol) (left : List Symbol) (h stop : Symbol) (rest : List Symbol),
      (h = Symbol.blank ∨ h = Symbol.zero) →
      (∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero) →
      (stop = Symbol.one ∨ stop = Symbol.mark) →
      (steps walkRightToOne
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ stop :: rest⟩⟩
          (pre.length + 2)).tape =
        ⟨pre.reverse ++ h :: left, stop, rest⟩ := by
  intro pre
  induction pre with
  | nil =>
      intro left h stop rest h_h _ h_stop
      show (steps walkRightToOne
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, stop :: rest⟩⟩ 2).tape = _
      rw [show (2 : Nat) = 1 + 1 from rfl, steps_add]
      change (steps walkRightToOne
                (step walkRightToOne
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, stop :: rest⟩⟩) 1).tape = _
      rw [step_walkRightToOne_cross ⟨left, h, stop :: rest⟩ h_h]
      have hmR : (⟨left, h, stop :: rest⟩ : Tape).moveRight = ⟨h :: left, stop, rest⟩ := by
        simp [Tape.moveRight]
      rw [hmR]
      change (step walkRightToOne
                ⟨MachineState.running ⟨0, by omega⟩, ⟨h :: left, stop, rest⟩⟩).tape = _
      rw [step_walkRightToOne_stop ⟨h :: left, stop, rest⟩ h_stop]
      simp
  | cons p ps ih =>
      intro left h stop rest h_h h_pre h_stop
      have hp : p = Symbol.blank ∨ p = Symbol.zero := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => h_pre s (by simp [hs])
      show (steps walkRightToOne
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, (p :: ps) ++ stop :: rest⟩⟩
              (ps.length + 1 + 2)).tape = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change (steps walkRightToOne
                (step walkRightToOne
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, p :: (ps ++ stop :: rest)⟩⟩)
                (ps.length + 2)).tape = _
      rw [step_walkRightToOne_cross ⟨left, h, p :: (ps ++ stop :: rest)⟩ h_h]
      have hmR : (⟨left, h, p :: (ps ++ stop :: rest)⟩ : Tape).moveRight =
          ⟨h :: left, p, ps ++ stop :: rest⟩ := by simp [Tape.moveRight]
      rw [hmR, ih (h :: left) p stop rest hp hps h_stop]
      show (⟨ps.reverse ++ p :: h :: left, stop, rest⟩ : Tape) = _
      rw [List.reverse_cons]; simp [List.append_assoc]

/-- **`walkRightToOne` halt-accepts** after `pre.length + 2` steps. -/
theorem walkRightToOne_acceptsAt :
    ∀ (pre : List Symbol) (left : List Symbol) (h stop : Symbol) (rest : List Symbol),
      (h = Symbol.blank ∨ h = Symbol.zero) →
      (∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero) →
      (stop = Symbol.one ∨ stop = Symbol.mark) →
      (steps walkRightToOne
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ stop :: rest⟩⟩
          (pre.length + 2)).state = MachineState.halted HaltState.accept := by
  intro pre
  induction pre with
  | nil =>
      intro left h stop rest h_h _ h_stop
      show (steps walkRightToOne
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, stop :: rest⟩⟩ 2).state = _
      rw [show (2 : Nat) = 1 + 1 from rfl, steps_add]
      change (steps walkRightToOne
                (step walkRightToOne
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, stop :: rest⟩⟩) 1).state = _
      rw [step_walkRightToOne_cross ⟨left, h, stop :: rest⟩ h_h]
      have hmR : (⟨left, h, stop :: rest⟩ : Tape).moveRight = ⟨h :: left, stop, rest⟩ := by
        simp [Tape.moveRight]
      rw [hmR]
      exact congrArg Config.state (step_walkRightToOne_stop ⟨h :: left, stop, rest⟩ h_stop)
  | cons p ps ih =>
      intro left h stop rest h_h h_pre h_stop
      have hp : p = Symbol.blank ∨ p = Symbol.zero := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => h_pre s (by simp [hs])
      show (steps walkRightToOne
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, (p :: ps) ++ stop :: rest⟩⟩
              (ps.length + 1 + 2)).state = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change (steps walkRightToOne
                (step walkRightToOne
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, p :: (ps ++ stop :: rest)⟩⟩)
                (ps.length + 2)).state = _
      rw [step_walkRightToOne_cross ⟨left, h, p :: (ps ++ stop :: rest)⟩ h_h]
      have hmR : (⟨left, h, p :: (ps ++ stop :: rest)⟩ : Tape).moveRight =
          ⟨h :: left, p, ps ++ stop :: rest⟩ := by simp [Tape.moveRight]
      rw [hmR]
      exact ih (h :: left) p stop rest hp hps h_stop

/-- **`walkRightToOne` is still running** for any `i ≤ pre.length + 1`. -/
theorem walkRightToOne_running_at (i : Nat) :
    ∀ (left : List Symbol) (pre : List Symbol) (h stop : Symbol) (rest : List Symbol),
      (h = Symbol.blank ∨ h = Symbol.zero) →
      (∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero) →
      (stop = Symbol.one ∨ stop = Symbol.mark) →
      i ≤ pre.length + 1 →
      (steps walkRightToOne
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ stop :: rest⟩⟩
          i).state = MachineState.running ⟨0, by omega⟩ := by
  induction i with
  | zero => intros; rfl
  | succ k ih =>
      intro left pre h stop rest h_h h_pre h_stop h_le
      rw [show k + 1 = 1 + k from by omega, steps_add]
      change (steps walkRightToOne
                (step walkRightToOne
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ stop :: rest⟩⟩) k).state = _
      rw [step_walkRightToOne_cross ⟨left, h, pre ++ stop :: rest⟩ h_h]
      cases pre with
      | nil =>
          have h_k : k = 0 := by simpa using h_le
          subst h_k
          have hmR : (⟨left, h, [] ++ stop :: rest⟩ : Tape).moveRight =
              ⟨h :: left, stop, rest⟩ := by simp [Tape.moveRight]
          rw [hmR]; rfl
      | cons p ps =>
          have hp : p = Symbol.blank ∨ p = Symbol.zero := h_pre p (by simp)
          have hps : ∀ s ∈ ps, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => h_pre s (by simp [hs])
          have hmR : (⟨left, h, (p :: ps) ++ stop :: rest⟩ : Tape).moveRight =
              ⟨h :: left, p, ps ++ stop :: rest⟩ := by simp [Tape.moveRight]
          rw [hmR]
          exact ih (h :: left) ps p stop rest hp hps h_stop (by simp at h_le ⊢; omega)

-- ============================================================================
-- Section 61b: walkRightToBlank interior variant (halt at an interior blank)
-- ============================================================================

/-- **Interior tape post-condition for `walkRightToBlank`.** Crossing the
    nonblank cells `head :: pre` to the first interior `blank`. (Mirror of
    `walkLeftToBlank_interior_tape_at`.) -/
theorem walkRightToBlank_interior_tape_at :
    ∀ (pre : List Symbol) (left : List Symbol) (head : Symbol) (rest : List Symbol),
      head ≠ Symbol.blank → (∀ s ∈ pre, s ≠ Symbol.blank) →
      (steps walkRightToBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, pre ++ Symbol.blank :: rest⟩⟩
          (pre.length + 2)).tape =
        ⟨pre.reverse ++ head :: left, Symbol.blank, rest⟩ := by
  intro pre
  induction pre with
  | nil =>
      intro left head rest h_head _
      show (steps walkRightToBlank
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, Symbol.blank :: rest⟩⟩ 2).tape = _
      change (steps walkRightToBlank
                (step walkRightToBlank
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, Symbol.blank :: rest⟩⟩) 1).tape = _
      rw [step_walkRightToBlank_nonblank ⟨left, head, Symbol.blank :: rest⟩ h_head]
      have hmR : (⟨left, head, Symbol.blank :: rest⟩ : Tape).moveRight =
          ⟨head :: left, Symbol.blank, rest⟩ := by simp [Tape.moveRight]
      rw [hmR]
      change (step walkRightToBlank
                ⟨MachineState.running ⟨0, by omega⟩, ⟨head :: left, Symbol.blank, rest⟩⟩).tape = _
      rw [step_walkRightToBlank_blank ⟨head :: left, Symbol.blank, rest⟩ rfl]
      simp
  | cons p ps ih =>
      intro left head rest h_head h_pre
      have hp : p ≠ Symbol.blank := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s ≠ Symbol.blank := fun s hs => h_pre s (by simp [hs])
      show (steps walkRightToBlank
              ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, (p :: ps) ++ Symbol.blank :: rest⟩⟩
              (ps.length + 1 + 2)).tape = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change (steps walkRightToBlank
                (step walkRightToBlank
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, p :: (ps ++ Symbol.blank :: rest)⟩⟩)
                (ps.length + 2)).tape = _
      rw [step_walkRightToBlank_nonblank ⟨left, head, p :: (ps ++ Symbol.blank :: rest)⟩ h_head]
      have hmR : (⟨left, head, p :: (ps ++ Symbol.blank :: rest)⟩ : Tape).moveRight =
          ⟨head :: left, p, ps ++ Symbol.blank :: rest⟩ := by simp [Tape.moveRight]
      rw [hmR, ih (head :: left) p rest hp hps]
      show (⟨ps.reverse ++ p :: head :: left, Symbol.blank, rest⟩ : Tape) = _
      rw [List.reverse_cons]; simp [List.append_assoc]

/-- **`walkRightToBlank` halt-accepts** at the interior blank after
    `pre.length + 2` steps. -/
theorem walkRightToBlank_interior_acceptsAt :
    ∀ (pre : List Symbol) (left : List Symbol) (head : Symbol) (rest : List Symbol),
      head ≠ Symbol.blank → (∀ s ∈ pre, s ≠ Symbol.blank) →
      (steps walkRightToBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, pre ++ Symbol.blank :: rest⟩⟩
          (pre.length + 2)).state = MachineState.halted HaltState.accept := by
  intro pre
  induction pre with
  | nil =>
      intro left head rest h_head _
      change (steps walkRightToBlank
                (step walkRightToBlank
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, Symbol.blank :: rest⟩⟩) 1).state = _
      rw [step_walkRightToBlank_nonblank ⟨left, head, Symbol.blank :: rest⟩ h_head]
      have hmR : (⟨left, head, Symbol.blank :: rest⟩ : Tape).moveRight =
          ⟨head :: left, Symbol.blank, rest⟩ := by simp [Tape.moveRight]
      rw [hmR]
      exact congrArg Config.state (step_walkRightToBlank_blank ⟨head :: left, Symbol.blank, rest⟩ rfl)
  | cons p ps ih =>
      intro left head rest h_head h_pre
      have hp : p ≠ Symbol.blank := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s ≠ Symbol.blank := fun s hs => h_pre s (by simp [hs])
      rw [show (p :: ps).length + 2 = 1 + (ps.length + 2) from by simp; omega, steps_add]
      change (steps walkRightToBlank
                (step walkRightToBlank
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, p :: (ps ++ Symbol.blank :: rest)⟩⟩)
                (ps.length + 2)).state = _
      rw [step_walkRightToBlank_nonblank ⟨left, head, p :: (ps ++ Symbol.blank :: rest)⟩ h_head]
      have hmR : (⟨left, head, p :: (ps ++ Symbol.blank :: rest)⟩ : Tape).moveRight =
          ⟨head :: left, p, ps ++ Symbol.blank :: rest⟩ := by simp [Tape.moveRight]
      rw [hmR]
      exact ih (head :: left) p rest hp hps

/-- **`walkRightToBlank` is still running** for any `i ≤ pre.length + 1`. -/
theorem walkRightToBlank_interior_running_at (i : Nat) :
    ∀ (left : List Symbol) (pre : List Symbol) (head : Symbol) (rest : List Symbol),
      head ≠ Symbol.blank → (∀ s ∈ pre, s ≠ Symbol.blank) →
      i ≤ pre.length + 1 →
      (steps walkRightToBlank
          ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, pre ++ Symbol.blank :: rest⟩⟩
          i).state = MachineState.running ⟨0, by omega⟩ := by
  induction i with
  | zero => intros; rfl
  | succ k ih =>
      intro left pre head rest h_head h_pre h_le
      rw [show k + 1 = 1 + k from by omega, steps_add]
      change (steps walkRightToBlank
                (step walkRightToBlank
                  ⟨MachineState.running ⟨0, by omega⟩, ⟨left, head, pre ++ Symbol.blank :: rest⟩⟩) k).state = _
      rw [step_walkRightToBlank_nonblank ⟨left, head, pre ++ Symbol.blank :: rest⟩ h_head]
      cases pre with
      | nil =>
          have h_k : k = 0 := by simpa using h_le
          subst h_k
          have hmR : (⟨left, head, [] ++ Symbol.blank :: rest⟩ : Tape).moveRight =
              ⟨head :: left, Symbol.blank, rest⟩ := by simp [Tape.moveRight]
          rw [hmR]; rfl
      | cons p ps =>
          have hp : p ≠ Symbol.blank := h_pre p (by simp)
          have hps : ∀ s ∈ ps, s ≠ Symbol.blank := fun s hs => h_pre s (by simp [hs])
          have hmR : (⟨left, head, (p :: ps) ++ Symbol.blank :: rest⟩ : Tape).moveRight =
              ⟨head :: left, p, ps ++ Symbol.blank :: rest⟩ := by simp [Tape.moveRight]
          rw [hmR]
          exact ih (head :: left) ps p rest hp hps (by simp at h_le ⊢; omega)

-- ============================================================================
-- Section 62: addCOnes behavior
-- ============================================================================

/-- `addCOnes c` at state `i < c`: write `one`, move right, advance state. -/
theorem step_addCOnes_advance (c i : Nat) (h_lt : i < c) (t : Tape) :
    step (addCOnes c) { state := MachineState.running ⟨i, by omega⟩, tape := t } =
      { state := MachineState.running ⟨i + 1, by omega⟩, tape := (t.write Symbol.one).moveRight } := by
  unfold step; simp only
  show (let tr := (addCOnes c).transition ⟨i, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config (c + 1))) = _
  have h_ne : i ≠ c := Nat.ne_of_lt h_lt
  show (let tr : Transition (c + 1) :=
          (if _h : i = c then
              { nextState := MachineState.halted HaltState.accept, write := Symbol.mark, move := Direction.stay }
            else { nextState := MachineState.running ⟨i + 1, by omega⟩, write := Symbol.one, move := Direction.right })
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config (c + 1))) = _
  rw [dif_neg h_ne]; rfl

/-- `addCOnes c` at state `c` (final): write `mark`, stay, halt-accept. -/
theorem step_addCOnes_halt (c : Nat) (t : Tape) :
    step (addCOnes c) { state := MachineState.running ⟨c, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t.write Symbol.mark } := by
  unfold step; simp only
  show (let tr := (addCOnes c).transition ⟨c, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config (c + 1))) = _
  show (let tr : Transition (c + 1) :=
          (if _h : c = c then
              { nextState := MachineState.halted HaltState.accept, write := Symbol.mark, move := Direction.stay }
            else { nextState := MachineState.running ⟨c + 1, by omega⟩, write := Symbol.one, move := Direction.right })
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config (c + 1))) = _
  rw [dif_pos rfl]; rfl

/-- **Config post-condition for `addCOnes c`** started at state `i` with
    `i + r = c`, on a tape `⟨left, h, []⟩`: after `r + 1` steps it
    halt-accepts with `r` ones prepended onto `left` and a `mark` head. -/
theorem addCOnes_config_remaining (c : Nat) :
    ∀ (r i : Nat) (_h_eq : i + r = c) (left : List Symbol) (h : Symbol),
      steps (addCOnes c) ⟨MachineState.running ⟨i, by omega⟩, ⟨left, h, []⟩⟩ (r + 1)
        = ⟨MachineState.halted HaltState.accept, ⟨List.replicate r Symbol.one ++ left, Symbol.mark, []⟩⟩ := by
  intro r
  induction r with
  | zero =>
      intro i h_eq left h
      have h_i : i = c := by omega
      have h_state_eq :
          (⟨MachineState.running ⟨i, by omega⟩, (⟨left, h, []⟩ : Tape)⟩ : Config (c + 1)) =
          ⟨MachineState.running ⟨c, by omega⟩, ⟨left, h, []⟩⟩ := by
        congr 1; congr 1; apply Fin.ext; exact h_i
      show steps (addCOnes c) ⟨MachineState.running ⟨i, by omega⟩, ⟨left, h, []⟩⟩ (0 + 1) = _
      rw [h_state_eq]
      change step (addCOnes c) ⟨MachineState.running ⟨c, by omega⟩, ⟨left, h, []⟩⟩ = _
      rw [step_addCOnes_halt c ⟨left, h, []⟩]; rfl
  | succ k ih =>
      intro i h_eq left h
      have h_lt : i < c := by omega
      rw [show k + 1 + 1 = 1 + (k + 1) from by omega, steps_add]
      change steps (addCOnes c) (step (addCOnes c)
                ⟨MachineState.running ⟨i, by omega⟩, ⟨left, h, []⟩⟩) (k + 1) = _
      rw [step_addCOnes_advance c i h_lt ⟨left, h, []⟩]
      have hmv : ((⟨left, h, []⟩ : Tape).write Symbol.one).moveRight =
          ⟨Symbol.one :: left, Symbol.blank, []⟩ := by simp [Tape.write, Tape.moveRight]
      rw [hmv, ih (i + 1) (by omega) (Symbol.one :: left) Symbol.blank]
      simp [List.replicate_succ', List.append_assoc]

/-- Tape post-condition for `addCOnes c` from the start state. -/
theorem addCOnes_tape (c : Nat) (left : List Symbol) (h : Symbol) :
    (steps (addCOnes c) ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, []⟩⟩ (c + 1)).tape
      = ⟨List.replicate c Symbol.one ++ left, Symbol.mark, []⟩ :=
  congrArg Config.tape (addCOnes_config_remaining c c 0 (by omega) left h)

/-- `addCOnes c` halt-accepts in `c + 1` steps. -/
theorem addCOnes_acceptsAt (c : Nat) (left : List Symbol) (h : Symbol) :
    (steps (addCOnes c) ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, []⟩⟩ (c + 1)).state
      = MachineState.halted HaltState.accept :=
  congrArg Config.state (addCOnes_config_remaining c c 0 (by omega) left h)

-- ============================================================================
-- Section 63: sweepGap behavior (2-state parity counter)
-- ============================================================================

/-- `sweepGap` state 0 at `blank`: write `one`, move left, → state 1. -/
theorem step_sweepGap_0_blank (t : Tape) (h : t.head = Symbol.blank) :
    step sweepGap { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := (t.write Symbol.one).moveLeft } := by
  unfold step; simp only
  show (let tr := sweepGap.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]; rfl

/-- `sweepGap` state 1 at `blank`: write `blank`, move left, → state 0. -/
theorem step_sweepGap_1_blank (t : Tape) (h : t.head = Symbol.blank) :
    step sweepGap { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveLeft } := by
  unfold step; simp only
  show (let tr := sweepGap.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨0, by omega⟩,
          tape := applyMove (t.write Symbol.blank) Direction.left } : Config 2) = _
  have h_write : t.write Symbol.blank = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- `sweepGap` state 0 at `mark`: halt-accept, stay. -/
theorem step_sweepGap_0_mark (t : Tape) (h : t.head = Symbol.mark) :
    step sweepGap { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := sweepGap.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 2) = _
  have h_write : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- `sweepGap` state 1 at `mark`: halt-accept, stay. -/
theorem step_sweepGap_1_mark (t : Tape) (h : t.head = Symbol.mark) :
    step sweepGap { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := sweepGap.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 2) = _
  have h_write : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [h_write]; rfl

/-- The gap pattern left behind by `sweepGap`: `g` copies of `[blank, one]`
    (so exactly `g` ones), to the right of the delim. -/
def gapPat : Nat → List Symbol
  | 0 => []
  | g + 1 => gapPat g ++ [Symbol.blank, Symbol.one]

/-- **`sweepGap` tape post-condition.** From state 0 with head on the
    rightmost of `2(g+1)` gap blanks (head + `2g+1` more in `left`) followed
    by the delim `mark`, after `2g+3` steps the head lands on the delim with
    `gapPat (g+1)` (i.e. `g+1` ones) deposited to its right. -/
theorem sweepGap_tape (g : Nat) : ∀ (rest R : List Symbol),
    (steps sweepGap
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank, R⟩⟩
        (2 * g + 3)).tape =
      ⟨rest, Symbol.mark, gapPat (g + 1) ++ R⟩ := by
  induction g with
  | zero =>
      intro rest R
      have hrep : List.replicate (2 * 0 + 1) Symbol.blank = [Symbol.blank] := rfl
      rw [hrep]
      show (step sweepGap (step sweepGap (step sweepGap
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩⟩))).tape = _
      rw [step_sweepGap_0_blank ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩ rfl]
      have hm1 : ((⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩ : Tape).write Symbol.one).moveLeft
               = ⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ := by simp [Tape.write, Tape.moveLeft]
      rw [hm1, step_sweepGap_1_blank ⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ rfl]
      have hm2 : (⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ : Tape).moveLeft
               = ⟨rest, Symbol.mark, Symbol.blank :: Symbol.one :: R⟩ := by simp [Tape.moveLeft]
      rw [hm2, step_sweepGap_0_mark ⟨rest, Symbol.mark, Symbol.blank :: Symbol.one :: R⟩ rfl]
      show (⟨rest, Symbol.mark, Symbol.blank :: Symbol.one :: R⟩ : Tape) = _
      simp [gapPat]
  | succ g ih =>
      intro rest R
      have hrep : List.replicate (2 * (g + 1) + 1) Symbol.blank ++ Symbol.mark :: rest
                = Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest) := by
        rw [show 2 * (g + 1) + 1 = (2 * g + 1) + 1 + 1 from by omega,
            List.replicate_succ, List.replicate_succ]
        rfl
      rw [hrep]
      rw [show 2 * (g + 1) + 3 = 2 + (2 * g + 3) from by omega, steps_add]
      have hc0 : steps sweepGap
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
              Symbol.blank, R⟩⟩ 2
        = ⟨MachineState.running ⟨0, by omega⟩,
            ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank,
              Symbol.blank :: Symbol.one :: R⟩⟩ := by
        show step sweepGap (step sweepGap
                ⟨MachineState.running ⟨0, by omega⟩,
                  ⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                    Symbol.blank, R⟩⟩) = _
        rw [step_sweepGap_0_blank _ rfl]
        have hm1 : ((⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                      Symbol.blank, R⟩ : Tape).write Symbol.one).moveLeft
                 = ⟨Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                     Symbol.blank, Symbol.one :: R⟩ := by simp [Tape.write, Tape.moveLeft]
        rw [hm1, step_sweepGap_1_blank _ rfl]
        have hm2 : (⟨Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                     Symbol.blank, Symbol.one :: R⟩ : Tape).moveLeft
                 = ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank,
                     Symbol.blank :: Symbol.one :: R⟩ := by simp [Tape.moveLeft]
        rw [hm2]
      rw [hc0, ih rest (Symbol.blank :: Symbol.one :: R)]
      show (⟨rest, Symbol.mark, gapPat (g + 1) ++ Symbol.blank :: Symbol.one :: R⟩ : Tape) = _
      simp [gapPat, List.append_assoc]

-- ============================================================================
-- Section 64: resetDecrement single-step lemmas
-- ============================================================================

/-- `resetDecrement` state 0 at `zero`: consume (write blank), move right, → state 1. -/
theorem step_resetDecrement_0_zero (t : Tape) (h : t.head = Symbol.zero) :
    step resetDecrement { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := (t.write Symbol.blank).moveRight } := by
  unfold step; simp only
  show (let tr := resetDecrement.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.zero from h]; rfl

/-- `resetDecrement` state 0 at `blank`: skip (move right), stay state 0. -/
theorem step_resetDecrement_0_blank (t : Tape) (h : t.head = Symbol.blank) :
    step resetDecrement { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.running ⟨0, by omega⟩, tape := t.moveRight } := by
  unfold step; simp only
  show (let tr := resetDecrement.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨0, by omega⟩,
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 2) = _
  have hw : t.write Symbol.blank = t := by rw [← h]; exact Tape.write_read t
  rw [hw]; rfl

/-- `resetDecrement` state 0 at `mark`: halt-accept, stay. -/
theorem step_resetDecrement_0_mark (t : Tape) (h : t.head = Symbol.mark) :
    step resetDecrement { state := MachineState.running ⟨0, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := resetDecrement.transition ⟨0, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 2) = _
  have hw : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [hw]; rfl

/-- `resetDecrement` state 1 at `zero`: reset (write one), move right, stay state 1. -/
theorem step_resetDecrement_1_zero (t : Tape) (h : t.head = Symbol.zero) :
    step resetDecrement { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := (t.write Symbol.one).moveRight } := by
  unfold step; simp only
  show (let tr := resetDecrement.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.zero from h]; rfl

/-- `resetDecrement` state 1 at `blank`: skip (move right), stay state 1. -/
theorem step_resetDecrement_1_blank (t : Tape) (h : t.head = Symbol.blank) :
    step resetDecrement { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := t.moveRight } := by
  unfold step; simp only
  show (let tr := resetDecrement.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.blank from h]
  show ({ state := MachineState.running ⟨1, by omega⟩,
          tape := applyMove (t.write Symbol.blank) Direction.right } : Config 2) = _
  have hw : t.write Symbol.blank = t := by rw [← h]; exact Tape.write_read t
  rw [hw]; rfl

/-- `resetDecrement` state 1 at `mark`: halt-accept, stay. -/
theorem step_resetDecrement_1_mark (t : Tape) (h : t.head = Symbol.mark) :
    step resetDecrement { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.halted HaltState.accept, tape := t } := by
  unfold step; simp only
  show (let tr := resetDecrement.transition ⟨1, by omega⟩ t.read
        ({ state := tr.nextState, tape := applyMove (t.write tr.write) tr.move } : Config 2)) = _
  rw [show t.read = Symbol.mark from h]
  show ({ state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.mark) Direction.stay } : Config 2) = _
  have hw : t.write Symbol.mark = t := by rw [← h]; exact Tape.write_read t
  rw [hw]; rfl

-- ============================================================================
-- Section 65: resetDecrement tape post-condition
-- ============================================================================

/-- The state-1 reset map: `zero ↦ one`, everything else fixed. -/
def flipZO : Symbol → Symbol
  | Symbol.zero => Symbol.one
  | s => s

/-- `resetDecrement` state 1 at a `blank`/`zero` cell: write `flipZO head`,
    move right, stay state 1. -/
theorem step_resetDecrement_1_cross (t : Tape) (h : t.head = Symbol.blank ∨ t.head = Symbol.zero) :
    step resetDecrement { state := MachineState.running ⟨1, by omega⟩, tape := t } =
      { state := MachineState.running ⟨1, by omega⟩, tape := (t.write (flipZO t.head)).moveRight } := by
  cases h with
  | inl h =>
      have hf : flipZO t.head = Symbol.blank := by rw [h]; rfl
      rw [hf, show t.write Symbol.blank = t from by rw [← h]; exact Tape.write_read t]
      exact step_resetDecrement_1_blank t h
  | inr h =>
      have hf : flipZO t.head = Symbol.one := by rw [h]; rfl
      rw [hf]; exact step_resetDecrement_1_zero t h

/-- **State-1 transforming sweep.** From state 1 over `blank`/`zero` cells
    (`h` then `pre`) up to a `mark`, after `pre.length + 2` steps the head
    lands on the mark with each cell mapped by `flipZO` and pushed (reversed)
    onto the left. -/
theorem resetDecrement_state1_run :
    ∀ (pre : List Symbol) (L : List Symbol) (h : Symbol) (rest : List Symbol),
      (h = Symbol.blank ∨ h = Symbol.zero) → (∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero) →
      steps resetDecrement
          ⟨MachineState.running ⟨1, by omega⟩, ⟨L, h, pre ++ Symbol.mark :: rest⟩⟩ (pre.length + 2)
        = ⟨MachineState.halted HaltState.accept,
            ⟨(pre.map flipZO).reverse ++ flipZO h :: L, Symbol.mark, rest⟩⟩ := by
  intro pre
  induction pre with
  | nil =>
      intro L h rest h_h _
      change step resetDecrement
                (step resetDecrement ⟨MachineState.running ⟨1, by omega⟩, ⟨L, h, Symbol.mark :: rest⟩⟩) = _
      rw [step_resetDecrement_1_cross ⟨L, h, Symbol.mark :: rest⟩ h_h]
      have hm : ((⟨L, h, Symbol.mark :: rest⟩ : Tape).write (flipZO h)).moveRight
              = ⟨flipZO h :: L, Symbol.mark, rest⟩ := by simp [Tape.write, Tape.moveRight]
      rw [hm]
      change step resetDecrement ⟨MachineState.running ⟨1, by omega⟩, ⟨flipZO h :: L, Symbol.mark, rest⟩⟩ = _
      rw [step_resetDecrement_1_mark ⟨flipZO h :: L, Symbol.mark, rest⟩ rfl]
      simp
  | cons p ps ih =>
      intro L h rest h_h h_pre
      have hp : p = Symbol.blank ∨ p = Symbol.zero := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => h_pre s (by simp [hs])
      show steps resetDecrement
              ⟨MachineState.running ⟨1, by omega⟩, ⟨L, h, (p :: ps) ++ Symbol.mark :: rest⟩⟩
              (ps.length + 1 + 2) = _
      rw [show ps.length + 1 + 2 = 1 + (ps.length + 2) from by omega, steps_add]
      change steps resetDecrement
                (step resetDecrement
                  ⟨MachineState.running ⟨1, by omega⟩, ⟨L, h, p :: (ps ++ Symbol.mark :: rest)⟩⟩) (ps.length + 2) = _
      rw [step_resetDecrement_1_cross ⟨L, h, p :: (ps ++ Symbol.mark :: rest)⟩ h_h]
      have hm : ((⟨L, h, p :: (ps ++ Symbol.mark :: rest)⟩ : Tape).write (flipZO h)).moveRight
              = ⟨flipZO h :: L, p, ps ++ Symbol.mark :: rest⟩ := by simp [Tape.write, Tape.moveRight]
      rw [hm, ih (flipZO h :: L) p rest hp hps]
      simp [List.map_cons, List.reverse_cons, List.append_assoc]

/-- **`resetDecrement` tape post-condition.** From state 0 with head on the
    leading `blank` of `[blank, zero] ++ pre` (`pre` all `blank`/`zero`) up to
    a `mark`: skip the blank, consume the first `zero` (→ blank), reset the
    rest via `flipZO`, halt on the mark. (`pre = gapPatZ (g-1)` flattened.) -/
theorem resetDecrement_tape (pre : List Symbol) (L rest : List Symbol)
    (h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero) :
    steps resetDecrement
        ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩
        (pre.length + 3)
      = ⟨MachineState.halted HaltState.accept,
          ⟨(pre.map flipZO).reverse ++ Symbol.blank :: Symbol.blank :: L, Symbol.mark, rest⟩⟩ := by
  cases pre with
  | nil =>
      change step resetDecrement (step resetDecrement (step resetDecrement
                ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, Symbol.zero :: Symbol.mark :: rest⟩⟩)) = _
      rw [step_resetDecrement_0_blank ⟨L, Symbol.blank, Symbol.zero :: Symbol.mark :: rest⟩ rfl]
      have hm1 : (⟨L, Symbol.blank, Symbol.zero :: Symbol.mark :: rest⟩ : Tape).moveRight
              = ⟨Symbol.blank :: L, Symbol.zero, Symbol.mark :: rest⟩ := by simp [Tape.moveRight]
      rw [hm1, step_resetDecrement_0_zero ⟨Symbol.blank :: L, Symbol.zero, Symbol.mark :: rest⟩ rfl]
      have hm2 : ((⟨Symbol.blank :: L, Symbol.zero, Symbol.mark :: rest⟩ : Tape).write Symbol.blank).moveRight
              = ⟨Symbol.blank :: Symbol.blank :: L, Symbol.mark, rest⟩ := by simp [Tape.write, Tape.moveRight]
      rw [hm2, step_resetDecrement_1_mark ⟨Symbol.blank :: Symbol.blank :: L, Symbol.mark, rest⟩ rfl]
      simp
  | cons p ps =>
      have hp : p = Symbol.blank ∨ p = Symbol.zero := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => h_pre s (by simp [hs])
      show steps resetDecrement
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨L, Symbol.blank, Symbol.zero :: (p :: ps) ++ Symbol.mark :: rest⟩⟩ (ps.length + 1 + 3) = _
      rw [show ps.length + 1 + 3 = 1 + (1 + (ps.length + 2)) from by omega, steps_add, steps_add]
      change steps resetDecrement
                (step resetDecrement (step resetDecrement
                  ⟨MachineState.running ⟨0, by omega⟩,
                    ⟨L, Symbol.blank, Symbol.zero :: p :: (ps ++ Symbol.mark :: rest)⟩⟩)) (ps.length + 2) = _
      rw [step_resetDecrement_0_blank ⟨L, Symbol.blank, Symbol.zero :: p :: (ps ++ Symbol.mark :: rest)⟩ rfl]
      have hm1 : (⟨L, Symbol.blank, Symbol.zero :: p :: (ps ++ Symbol.mark :: rest)⟩ : Tape).moveRight
              = ⟨Symbol.blank :: L, Symbol.zero, p :: (ps ++ Symbol.mark :: rest)⟩ := by simp [Tape.moveRight]
      rw [hm1, step_resetDecrement_0_zero ⟨Symbol.blank :: L, Symbol.zero, p :: (ps ++ Symbol.mark :: rest)⟩ rfl]
      have hm2 : ((⟨Symbol.blank :: L, Symbol.zero, p :: (ps ++ Symbol.mark :: rest)⟩ : Tape).write Symbol.blank).moveRight
              = ⟨Symbol.blank :: Symbol.blank :: L, p, ps ++ Symbol.mark :: rest⟩ := by simp [Tape.write, Tape.moveRight]
      rw [hm2, resetDecrement_state1_run ps (Symbol.blank :: Symbol.blank :: L) p rest hp hps]
      simp [List.map_cons, List.reverse_cons, List.append_assoc]

/-- **State-1 running invariant.** From state 1 over `blank`/`zero` cells (`h`
    then `pre`) up to a `mark`, the machine stays running for every
    `i ≤ pre.length + 1` (it halts on the mark at `pre.length + 2`). Mirror of
    `walkLeftToMark_running_at`. -/
theorem resetDecrement_state1_running (i : Nat) :
    ∀ (L : List Symbol) (pre : List Symbol) (h : Symbol) (rest : List Symbol),
      (h = Symbol.blank ∨ h = Symbol.zero) →
      (∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero) →
      i ≤ pre.length + 1 →
      ∃ q, (steps resetDecrement
          ⟨MachineState.running ⟨1, by omega⟩, ⟨L, h, pre ++ Symbol.mark :: rest⟩⟩ i).state
          = MachineState.running q := by
  induction i with
  | zero => intro L pre h rest _ _ _; exact ⟨_, rfl⟩
  | succ k ih =>
      intro L pre h rest h_h h_pre h_le
      rw [show k + 1 = 1 + k from by omega, steps_add]
      change ∃ q, (steps resetDecrement
                (step resetDecrement
                  ⟨MachineState.running ⟨1, by omega⟩, ⟨L, h, pre ++ Symbol.mark :: rest⟩⟩) k).state
                = MachineState.running q
      rw [step_resetDecrement_1_cross ⟨L, h, pre ++ Symbol.mark :: rest⟩ h_h]
      cases pre with
      | nil =>
          have h_k : k = 0 := by simpa using h_le
          subst h_k
          exact ⟨_, rfl⟩
      | cons p ps =>
          have hp : p = Symbol.blank ∨ p = Symbol.zero := h_pre p (by simp)
          have hps : ∀ s ∈ ps, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => h_pre s (by simp [hs])
          have hm : ((⟨L, h, (p :: ps) ++ Symbol.mark :: rest⟩ : Tape).write (flipZO h)).moveRight
                  = ⟨flipZO h :: L, p, ps ++ Symbol.mark :: rest⟩ := by simp [Tape.write, Tape.moveRight]
          rw [hm]
          exact ih (flipZO h :: L) ps p rest hp hps (by simp at h_le ⊢; omega)

/-- **`resetDecrement` running invariant** (state 0 entry). Running for every
    `i < pre.length + 3`: i=0,1 in state 0 (skip the blank, then consume the
    first zero), i≥2 in state 1 (the `flipZO` sweep, via
    `resetDecrement_state1_running`). -/
theorem resetDecrement_running (pre L rest : List Symbol)
    (h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero) :
    ∀ i, i < pre.length + 3 → ∃ q, (steps resetDecrement
        ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩ i).state
        = MachineState.running q := by
  intro i hi
  match i with
  | 0 => exact ⟨_, rfl⟩
  | 1 =>
      refine ⟨⟨0, by omega⟩, ?_⟩
      show (step resetDecrement
          ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩).state = _
      rw [step_resetDecrement_0_blank ⟨L, Symbol.blank, Symbol.zero :: pre ++ Symbol.mark :: rest⟩ rfl]
  | (j + 2) =>
      cases pre with
      | nil =>
          have hj : j = 0 := by simp at hi; omega
          subst hj
          refine ⟨⟨1, by omega⟩, ?_⟩
          show (step resetDecrement (step resetDecrement
              ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, Symbol.zero :: ([] : List Symbol) ++ Symbol.mark :: rest⟩⟩)).state = _
          rw [step_resetDecrement_0_blank ⟨L, Symbol.blank, Symbol.zero :: ([] : List Symbol) ++ Symbol.mark :: rest⟩ rfl]
          have hm1 : (⟨L, Symbol.blank, Symbol.zero :: ([] : List Symbol) ++ Symbol.mark :: rest⟩ : Tape).moveRight
                  = ⟨Symbol.blank :: L, Symbol.zero, Symbol.mark :: rest⟩ := by simp [Tape.moveRight]
          rw [hm1, step_resetDecrement_0_zero ⟨Symbol.blank :: L, Symbol.zero, Symbol.mark :: rest⟩ rfl]
      | cons p ps =>
          rw [show j + 2 = 2 + j from by omega, steps_add]
          have hp : p = Symbol.blank ∨ p = Symbol.zero := h_pre p (by simp)
          have hps : ∀ s ∈ ps, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => h_pre s (by simp [hs])
          have hstep2 : steps resetDecrement
              ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, Symbol.zero :: (p :: ps) ++ Symbol.mark :: rest⟩⟩ 2
              = ⟨MachineState.running ⟨1, by omega⟩, ⟨Symbol.blank :: Symbol.blank :: L, p, ps ++ Symbol.mark :: rest⟩⟩ := by
            show step resetDecrement (step resetDecrement
                ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, Symbol.zero :: (p :: ps) ++ Symbol.mark :: rest⟩⟩) = _
            rw [step_resetDecrement_0_blank ⟨L, Symbol.blank, Symbol.zero :: (p :: ps) ++ Symbol.mark :: rest⟩ rfl]
            have hm1 : (⟨L, Symbol.blank, Symbol.zero :: (p :: ps) ++ Symbol.mark :: rest⟩ : Tape).moveRight
                    = ⟨Symbol.blank :: L, Symbol.zero, (p :: ps) ++ Symbol.mark :: rest⟩ := by simp [Tape.moveRight]
            rw [hm1, step_resetDecrement_0_zero ⟨Symbol.blank :: L, Symbol.zero, (p :: ps) ++ Symbol.mark :: rest⟩ rfl]
            have hm2 : ((⟨Symbol.blank :: L, Symbol.zero, (p :: ps) ++ Symbol.mark :: rest⟩ : Tape).write Symbol.blank).moveRight
                    = ⟨Symbol.blank :: Symbol.blank :: L, p, ps ++ Symbol.mark :: rest⟩ := by simp [Tape.write, Tape.moveRight]
            rw [hm2]
          rw [hstep2]
          exact resetDecrement_state1_running j (Symbol.blank :: Symbol.blank :: L) ps p rest hp hps (by simp at hi; omega)

-- ============================================================================
-- Section 66: p3aBody one-iteration behavior (reconstruct loop body)
-- ============================================================================

/-- One iteration of the reconstruct body `p3aBody v` (six-component seq via
    five `steps_seq_chain_full`). See doc 22 for the invariant + trace. -/
theorem p3aBody_seq_run (v b : Symbol) (cs m' : Nat) (emitted tail : List Symbol)
    (h_emitted : ∀ s ∈ emitted, s ≠ Symbol.blank) (h_v : v ≠ Symbol.blank)
    (h_b : b ≠ Symbol.blank) :
    ∃ N, steps (p3aBody v)
        ⟨MachineState.running (p3aBody v).start,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            v, Symbol.mark :: b :: tail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark ::
              (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
            b, tail⟩⟩
    ∧ (∀ i, i < N → ∃ q, (steps (p3aBody v)
        ⟨MachineState.running (p3aBody v).start,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            v, Symbol.mark :: b :: tail⟩⟩ i).state = MachineState.running q) := by
  unfold p3aBody
  have h_emrev_mark : ∀ s ∈ emitted.reverse ++ [Symbol.mark], s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_append] at hs
    rcases hs with h | h
    · rw [List.mem_reverse] at h; exact h_emitted s h
    · simp only [List.mem_singleton] at h; rw [h]; decide
  -- ===== EF = seq walkRightToBlank walkRightToNonblank, from tD =====
  have hEF := steps_seq_chain_full walkRightToBlank walkRightToNonblank
    (⟨List.replicate m' Symbol.blank ++ [Symbol.mark], v,
        (emitted.reverse ++ [Symbol.mark]) ++ Symbol.blank ::
          (List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail)⟩ : Tape)
    (⟨Symbol.mark :: (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
        Symbol.blank, List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail⟩ : Tape)
    (⟨List.replicate (cs + 2) Symbol.blank ++
        Symbol.mark :: (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
        b, tail⟩ : Tape)
    ((emitted.reverse ++ [Symbol.mark]).length + 1) (cs + 3)
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToBlank_interior_running_at i
        (List.replicate m' Symbol.blank ++ [Symbol.mark]) (emitted.reverse ++ [Symbol.mark]) v
        (List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail) h_v h_emrev_mark hi⟩)
    (walkRightToBlank_interior_acceptsAt (emitted.reverse ++ [Symbol.mark])
        (List.replicate m' Symbol.blank ++ [Symbol.mark]) v
        (List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail) h_v h_emrev_mark)
    ((walkRightToBlank_interior_tape_at (emitted.reverse ++ [Symbol.mark])
        (List.replicate m' Symbol.blank ++ [Symbol.mark]) v
        (List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail) h_v h_emrev_mark).trans
      (by simp [List.reverse_append, List.append_assoc]))
    (walkRightToNonblank_acceptsAt (cs + 1) b tail h_b)
    (walkRightToNonblank_tape_at (cs + 1) b tail h_b)
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToNonblank_running_at i _ (cs + 1) b tail h_b (by omega)⟩)
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  -- ===== DEF = seq (writeAndHalt v) EF, from tC =====
  have hDEF := steps_seq_chain_full (writeAndHalt v Direction.stay)
    (seq walkRightToBlank walkRightToNonblank)
    (⟨List.replicate m' Symbol.blank ++ [Symbol.mark], Symbol.blank,
        (emitted.reverse ++ [Symbol.mark]) ++ Symbol.blank ::
          (List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail)⟩ : Tape)
    (⟨List.replicate m' Symbol.blank ++ [Symbol.mark], v,
        (emitted.reverse ++ [Symbol.mark]) ++ Symbol.blank ::
          (List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail)⟩ : Tape)
    (⟨List.replicate (cs + 2) Symbol.blank ++
        Symbol.mark :: (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
        b, tail⟩ : Tape)
    0 _
    (fun i hi => ⟨⟨0, by omega⟩, by have : i = 0 := Nat.le_zero.mp hi; subst this; rfl⟩)
    (congrArg Config.state (step_writeAndHalt v Direction.stay _))
    (congrArg Config.tape (step_writeAndHalt v Direction.stay _))
    (congrArg Config.state hEF.1)
    (congrArg Config.tape hEF.1)
    (fun i hi => hEF.2 i (by omega))
  -- ===== CDEF = seq walkLeftToBlank DEF, from tB =====
  have hCDEF := steps_seq_chain_full walkLeftToBlank
    (seq (writeAndHalt v Direction.stay) (seq walkRightToBlank walkRightToNonblank))
    (⟨emitted ++ Symbol.blank :: (List.replicate m' Symbol.blank ++ [Symbol.mark]), Symbol.mark,
        List.replicate (cs + 2) Symbol.blank ++ [b] ++ tail⟩ : Tape)
    (⟨List.replicate m' Symbol.blank ++ [Symbol.mark], Symbol.blank,
        (emitted.reverse ++ [Symbol.mark]) ++ Symbol.blank ::
          (List.replicate (cs + 1) Symbol.blank ++ [b] ++ tail)⟩ : Tape)
    (⟨List.replicate (cs + 2) Symbol.blank ++
        Symbol.mark :: (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
        b, tail⟩ : Tape)
    (emitted.length + 1) _
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToBlank_interior_running_at i
        (List.replicate (cs + 2) Symbol.blank ++ [b] ++ tail) emitted
        (List.replicate m' Symbol.blank ++ [Symbol.mark]) Symbol.mark h_mark h_emitted hi⟩)
    (walkLeftToBlank_interior_acceptsAt emitted (List.replicate m' Symbol.blank ++ [Symbol.mark])
        h_mark h_emitted)
    ((walkLeftToBlank_interior_tape_at emitted (List.replicate m' Symbol.blank ++ [Symbol.mark])
        h_mark h_emitted).trans (by simp [List.replicate_succ, List.append_assoc]))
    (congrArg Config.state hDEF.1)
    (congrArg Config.tape hDEF.1)
    (fun i hi => hDEF.2 i (by omega))
  -- ===== BCDEF = seq walkLeftToNonblank CDEF, from tA =====
  have hBCDEF := steps_seq_chain_full walkLeftToNonblank
    (seq walkLeftToBlank (seq (writeAndHalt v Direction.stay) (seq walkRightToBlank walkRightToNonblank)))
    (⟨List.replicate (cs + 1) Symbol.blank ++ [Symbol.mark] ++
        (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), Symbol.blank, b :: tail⟩ : Tape)
    (⟨emitted ++ Symbol.blank :: (List.replicate m' Symbol.blank ++ [Symbol.mark]), Symbol.mark,
        List.replicate (cs + 2) Symbol.blank ++ [b] ++ tail⟩ : Tape)
    (⟨List.replicate (cs + 2) Symbol.blank ++
        Symbol.mark :: (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
        b, tail⟩ : Tape)
    (cs + 2) _
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToNonblank_running_at i (b :: tail) (cs + 1) Symbol.mark
        (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]) h_mark (by omega)⟩)
    (walkLeftToNonblank_acceptsAt (cs + 1) Symbol.mark
        (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]) h_mark)
    ((walkLeftToNonblank_tape_at (cs + 1) Symbol.mark
        (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]) h_mark).trans
      (by simp [List.replicate_succ, List.append_assoc]))
    (congrArg Config.state hCDEF.1)
    (congrArg Config.tape hCDEF.1)
    (fun i hi => hCDEF.2 i (by omega))
  -- ===== ABCDEF = seq consumeScratchPair BCDEF = p3aBody v, from t0 =====
  have hABCDEF := steps_seq_chain_full consumeScratchPair
    (seq walkLeftToNonblank (seq walkLeftToBlank
      (seq (writeAndHalt v Direction.stay) (seq walkRightToBlank walkRightToNonblank))))
    (⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
        (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), v, Symbol.mark :: b :: tail⟩ : Tape)
    (⟨List.replicate (cs + 1) Symbol.blank ++ [Symbol.mark] ++
        (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), Symbol.blank, b :: tail⟩ : Tape)
    (⟨List.replicate (cs + 2) Symbol.blank ++
        Symbol.mark :: (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
        b, tail⟩ : Tape)
    1 _
    (fun i hi => by
      rcases Nat.lt_or_ge i 1 with h | h
      · have : i = 0 := by omega
        subst this; exact ⟨⟨0, by omega⟩, rfl⟩
      · have : i = 1 := by omega
        subst this
        exact ⟨⟨1, by omega⟩, congrArg Config.state
          (step_writePairAndHalt_state0 Symbol.blank Symbol.blank _)⟩)
    (congrArg Config.state (writePairAndHalt_config2 Symbol.blank Symbol.blank _))
    ((congrArg Config.tape (writePairAndHalt_config2 Symbol.blank Symbol.blank _)).trans
      (by simp [Tape.write, Tape.moveRight, List.replicate_succ, List.append_assoc]))
    (congrArg Config.state hBCDEF.1)
    (congrArg Config.tape hBCDEF.1)
    (fun i hi => hBCDEF.2 i (by omega))
  refine ⟨_, hABCDEF.1, ?_⟩
  intro i hi
  exact hABCDEF.2 i (by omega)

/-- **Dispatch-wrapped reconstruct body** (one outer-loop iteration). Mirrors
    `phase1Body_run`: from the loop invariant (head on the scratch bit `v`),
    `dispatch_by_bit (p3aBody zero) (p3aBody one)` reaches the `(k+1)`-invariant,
    is running throughout, and never re-hits the loop start reading the exit
    `mark`. -/
theorem p3aBody_run (v b : Symbol) (cs m' : Nat) (emitted tail : List Symbol)
    (h_v : v = Symbol.zero ∨ v = Symbol.one) (h_emitted : ∀ s ∈ emitted, s ≠ Symbol.blank)
    (h_b : b ≠ Symbol.blank) :
    ∃ N, steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            v, Symbol.mark :: b :: tail⟩⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark ::
              (emitted ++ v :: (List.replicate m' Symbol.blank ++ [Symbol.mark])),
            b, tail⟩⟩
    ∧ (∀ i ≤ N, ∃ q, (steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            v, Symbol.mark :: b :: tail⟩⟩ i).state = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            v, Symbol.mark :: b :: tail⟩⟩ i).state = MachineState.running ⟨0, by omega⟩
        ∧ (steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            v, Symbol.mark :: b :: tail⟩⟩ i).tape.read = Symbol.mark)) := by
  rcases h_v with rfl | rfl
  · -- v = zero
    obtain ⟨N, hcfg, hrun⟩ := p3aBody_seq_run Symbol.zero b cs m' emitted tail h_emitted (by decide) h_b
    have hstep1 : steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            Symbol.zero, Symbol.mark :: b :: tail⟩⟩ 1
        = ⟨MachineState.running ⟨1 + (p3aBody Symbol.zero).start.val,
            by have := (p3aBody Symbol.zero).start.isLt; omega⟩,
           ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            Symbol.zero, Symbol.mark :: b :: tail⟩⟩ :=
      step_dispatch_by_bit_zero (p3aBody Symbol.zero) (p3aBody Symbol.one) _ rfl
    refine ⟨N, ?_, ?_, ?_⟩
    · rw [show N + 1 = 1 + N from by omega, steps_add, hstep1]
      exact (steps_dispatch_mzero (p3aBody Symbol.zero) (p3aBody Symbol.one)
              ⟨MachineState.running (p3aBody Symbol.zero).start, ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), Symbol.zero, Symbol.mark :: b :: tail⟩⟩ N).trans (by rw [hcfg]; rfl)
    · intro i hi
      rcases i with _ | i'
      · exact ⟨_, rfl⟩
      · rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1]
        obtain ⟨q', hq'⟩ := hrun i' (by omega)
        exact ⟨_, (congrArg Config.state
          (steps_dispatch_mzero (p3aBody Symbol.zero) (p3aBody Symbol.one)
            ⟨MachineState.running (p3aBody Symbol.zero).start, ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), Symbol.zero, Symbol.mark :: b :: tail⟩⟩ i')).trans (by rw [hq']; rfl)⟩
    · intro i hi
      rcases i with _ | i'
      · rintro ⟨_, hr⟩; simp [Tape.read] at hr
      · rintro ⟨hs, _⟩
        obtain ⟨q', hq'⟩ := hrun i' (by omega)
        rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1] at hs
        have hst := congrArg Config.state
          (steps_dispatch_mzero (p3aBody Symbol.zero) (p3aBody Symbol.one)
            ⟨MachineState.running (p3aBody Symbol.zero).start, ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), Symbol.zero, Symbol.mark :: b :: tail⟩⟩ i')
        rw [hq'] at hst
        exact liftStateMZero_running_ne q' _ (hst.symm.trans hs)
  · -- v = one
    obtain ⟨N, hcfg, hrun⟩ := p3aBody_seq_run Symbol.one b cs m' emitted tail h_emitted (by decide) h_b
    have hstep1 : steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
              (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
            Symbol.one, Symbol.mark :: b :: tail⟩⟩ 1
        = step (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]),
              Symbol.one, Symbol.mark :: b :: tail⟩⟩ := rfl
    refine ⟨N, ?_, ?_, ?_⟩
    · rw [show N + 1 = 1 + N from by omega, steps_add, hstep1,
          step_dispatch_by_bit_one (p3aBody Symbol.zero) (p3aBody Symbol.one) _ rfl]
      exact (steps_dispatch_mone (p3aBody Symbol.zero) (p3aBody Symbol.one)
              ⟨MachineState.running (p3aBody Symbol.one).start, ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), Symbol.one, Symbol.mark :: b :: tail⟩⟩ N).trans (by rw [hcfg]; rfl)
    · intro i hi
      rcases i with _ | i'
      · exact ⟨_, rfl⟩
      · rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1,
            step_dispatch_by_bit_one (p3aBody Symbol.zero) (p3aBody Symbol.one) _ rfl]
        obtain ⟨q', hq'⟩ := hrun i' (by omega)
        exact ⟨_, (congrArg Config.state
          (steps_dispatch_mone (p3aBody Symbol.zero) (p3aBody Symbol.one)
            ⟨MachineState.running (p3aBody Symbol.one).start, ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), Symbol.one, Symbol.mark :: b :: tail⟩⟩ i')).trans (by rw [hq']; rfl)⟩
    · intro i hi
      rcases i with _ | i'
      · rintro ⟨_, hr⟩; simp [Tape.read] at hr
      · rintro ⟨hs, _⟩
        obtain ⟨q', hq'⟩ := hrun i' (by omega)
        rw [show i' + 1 = 1 + i' from by omega, steps_add, hstep1,
            step_dispatch_by_bit_one (p3aBody Symbol.zero) (p3aBody Symbol.one) _ rfl] at hs
        have hst := congrArg Config.state
          (steps_dispatch_mone (p3aBody Symbol.zero) (p3aBody Symbol.one)
            ⟨MachineState.running (p3aBody Symbol.one).start, ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ List.replicate (m' + 1) Symbol.blank ++ [Symbol.mark]), Symbol.one, Symbol.mark :: b :: tail⟩⟩ i')
        rw [hq'] at hst
        exact liftStateMOne_running_ne q' _ (hst.symm.trans hs)


/-- **Phase 3a reconstruct loop, full run.** Mirrors `phase1Loop_run`. -/
theorem p3aLoop_run : ∀ (bs : List Symbol) (cs : Nat) (emitted : List Symbol),
    (∀ v ∈ bs, v = Symbol.zero ∨ v = Symbol.one) → (∀ s ∈ emitted, s ≠ Symbol.blank) →
    ∃ M, steps p3aLoop
        ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
          (match bs with
           | [] => ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]),
               Symbol.mark, []⟩
           | v :: rest => ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
               (emitted ++ List.replicate (v :: rest).length Symbol.blank ++ [Symbol.mark]),
               v, Symbol.mark :: (pairsOf rest ++ [Symbol.mark])⟩)⟩ M
      = ⟨MachineState.halted HaltState.accept,
          ⟨List.replicate (cs + 2 * bs.length) Symbol.blank ++
            Symbol.mark :: (emitted ++ bs ++ [Symbol.mark]), Symbol.mark, []⟩⟩ := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  intro bs
  induction bs with
  | nil =>
      intro cs emitted _ _
      refine ⟨1, ?_⟩
      unfold p3aLoop
      show step (loop_with_exit (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark)
        ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]), Symbol.mark, []⟩⟩ = _
      rw [step_loop_with_exit_exit (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark
        ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]), Symbol.mark, []⟩ rfl]
      simp
  | cons v rest ih =>
      intro cs emitted h_bits h_emitted
      have h_v : v = Symbol.zero ∨ v = Symbol.one := h_bits v (by simp)
      have h_rest : ∀ w ∈ rest, w = Symbol.zero ∨ w = Symbol.one :=
        fun w hw => h_bits w (List.mem_cons_of_mem v hw)
      have h_v_nb : v ≠ Symbol.blank := by rcases h_v with rfl | rfl <;> decide
      have h_emitted' : ∀ s ∈ emitted ++ [v], s ≠ Symbol.blank := by
        intro s hs; rw [List.mem_append] at hs
        rcases hs with h | h
        · exact h_emitted s h
        · simp only [List.mem_singleton] at h; rw [h]; exact h_v_nb
      cases rest with
      | nil =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ := p3aBody_run v Symbol.mark cs 0 emitted [] h_v h_emitted h_mark
          obtain ⟨M, hM⟩ := ih (cs + 2) (emitted ++ [v]) h_rest h_emitted'
          refine ⟨(N + 1) + M, ?_⟩
          unfold p3aLoop
          rw [steps_add,
            loop_with_exit_runs_body_then_loops (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
              Symbol.mark
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate ([v] : List Symbol).length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg),
            show (steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
                  ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                    ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                        (emitted ++ List.replicate ([v] : List Symbol).length Symbol.blank ++ [Symbol.mark]),
                      v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩
                  (N + 1)).tape
                = ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark :: (emitted ++ [v] ++ [Symbol.mark]),
                    Symbol.mark, []⟩
              from (congrArg Config.tape hcfg).trans (by simp [List.append_assoc])]
          refine hM.trans ?_
          simp [List.append_assoc] <;> omega
      | cons w rest' =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ := p3aBody_run v w cs (rest'.length + 1)
            emitted (Symbol.mark :: (pairsOf rest' ++ [Symbol.mark])) h_v h_emitted
            (by rcases h_rest w (by simp) with rfl | rfl <;> decide)
          obtain ⟨M, hM⟩ := ih (cs + 2) (emitted ++ [v]) h_rest h_emitted'
          refine ⟨(N + 1) + M, ?_⟩
          unfold p3aLoop
          rw [steps_add,
            loop_with_exit_runs_body_then_loops (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
              Symbol.mark
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg),
            show (steps (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
                  ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                    ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                        (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                      v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩
                  (N + 1)).tape
                = ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark ::
                      (emitted ++ [v] ++ List.replicate (w :: rest').length Symbol.blank ++ [Symbol.mark]),
                    w, Symbol.mark :: (pairsOf rest' ++ [Symbol.mark])⟩
              from (congrArg Config.tape hcfg).trans (by simp [List.replicate_succ, List.append_assoc])]
          refine hM.trans ?_
          simp [List.append_assoc] <;> omega

-- ============================================================================
-- Section 67: phase3a prelude composition
-- ============================================================================

/-- Interleaving with `mark` preserves non-blankness: if every element of `l`
    is non-blank then so is every element of `pairsOf l`. -/
theorem pairsOf_nonblank : ∀ (l : List Symbol), (∀ s ∈ l, s ≠ Symbol.blank) →
    ∀ s ∈ pairsOf l, s ≠ Symbol.blank := by
  intro l
  induction l with
  | nil => intro _ s hs; simp [pairsOf] at hs
  | cons a as ih =>
      intro h s hs
      have hexp : pairsOf (a :: as) = a :: Symbol.mark :: pairsOf as := rfl
      rw [hexp, List.mem_cons, List.mem_cons] at hs
      rcases hs with h1 | h1 | h1
      · rw [h1]; exact h a (by simp)
      · rw [h1]; decide
      · exact ih (fun s' hs' => h s' (List.mem_cons_of_mem a hs')) s h1

/-- **Phase 3a prelude, full run.** From the phase-1 sentinel layout
    `⟨[], M_s, B^{n} · M_d · scratch⟩` (with `scratch = pairsOf (y::yt)`,
    `n = yt.length + 1`), the prelude places the end-mark `M_e` past the
    scratch and lands the head on the leftmost scratch bit `y` — exactly the
    `k = 0` loop-start config (`cs = 0`, `emitted = []`, `bs = y::yt`). -/
theorem p3aPrelude_run (y : Symbol) (yt : List Symbol)
    (h_ys : ∀ s ∈ y :: yt, s = Symbol.zero ∨ s = Symbol.one) :
    ∃ N, steps p3aPrelude
        ⟨MachineState.running p3aPrelude.start,
          ⟨[], Symbol.mark, List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]
            ++ pairsOf (y :: yt)⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]),
            y, Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩⟩
    ∧ (∀ i, i < N → ∃ q, (steps p3aPrelude
        ⟨MachineState.running p3aPrelude.start,
          ⟨[], Symbol.mark, List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]
            ++ pairsOf (y :: yt)⟩⟩ i).state = MachineState.running q) := by
  unfold p3aPrelude
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  have h_y : y ≠ Symbol.blank := by rcases h_ys y (by simp) with rfl | rfl <;> decide
  have h_yt_nb : ∀ s ∈ yt, s ≠ Symbol.blank :=
    fun s hs => by rcases h_ys s (List.mem_cons_of_mem y hs) with rfl | rfl <;> decide
  have h_pyt_nb : ∀ s ∈ pairsOf yt, s ≠ Symbol.blank := pairsOf_nonblank yt h_yt_nb
  have h_right_D : ∀ s ∈ Symbol.mark :: pairsOf yt, s ≠ Symbol.blank := by
    intro s hs; rw [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h_mark
    · exact h_pyt_nb s hs
  -- the walkLeftToBlank "pre": everything left of the gap, all non-blank
  have h_pre : ∀ s ∈ (pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark],
      s ≠ Symbol.blank := by
    intro s hs
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hs
    rcases hs with ((h | rfl) | rfl) | rfl
    · exact h_pyt_nb s h
    · exact h_mark
    · exact h_y
    · exact h_mark
  -- ===== GH = seq moveRightOnce moveRightOnce, from t6 =====
  have hGH := steps_seq_chain_full moveRightOnce moveRightOnce
    (⟨List.replicate yt.length Symbol.blank ++ [Symbol.mark], Symbol.blank,
        Symbol.mark :: y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    (⟨List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark,
        y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    0 1
    (fun i hi => ⟨⟨0, by omega⟩, by cases i with | zero => rfl | succ n => omega⟩)
    (congrArg Config.state (step_moveRightOnce _))
    ((congrArg Config.tape (step_moveRightOnce _)).trans
      (by simp [Tape.moveRight, List.replicate_succ]))
    (congrArg Config.state (step_moveRightOnce _))
    ((congrArg Config.tape (step_moveRightOnce _)).trans
      (by simp [Tape.moveRight]))
    (fun i hi => ⟨⟨0, by omega⟩, by cases i with | zero => rfl | succ n => omega⟩)
  -- ===== FGH = seq walkLeftToBlank GH, from t5 =====
  have hFGH := steps_seq_chain_full walkLeftToBlank (seq moveRightOnce moveRightOnce)
    (⟨((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]) ++
        Symbol.blank :: (List.replicate yt.length Symbol.blank ++ [Symbol.mark]),
        Symbol.mark, []⟩ : Tape)
    (⟨List.replicate yt.length Symbol.blank ++ [Symbol.mark], Symbol.blank,
        Symbol.mark :: y :: Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    (((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]).length + 1) _
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToBlank_interior_running_at i []
        ((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark])
        (List.replicate yt.length Symbol.blank ++ [Symbol.mark]) Symbol.mark h_mark h_pre hi⟩)
    (walkLeftToBlank_interior_acceptsAt
        ((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark])
        (List.replicate yt.length Symbol.blank ++ [Symbol.mark]) h_mark h_pre)
    ((walkLeftToBlank_interior_tape_at
        ((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark])
        (List.replicate yt.length Symbol.blank ++ [Symbol.mark]) h_mark h_pre).trans
      (by simp [List.reverse_append, List.reverse_cons, List.append_assoc]))
    (congrArg Config.state hGH.1)
    (congrArg Config.tape hGH.1)
    (fun i hi => hGH.2 i (by omega))
  -- ===== EFGH = seq (writeAndHalt mark) FGH, from t4 =====
  have hEFGH := steps_seq_chain_full (writeAndHalt Symbol.mark Direction.stay)
    (seq walkLeftToBlank (seq moveRightOnce moveRightOnce))
    (⟨((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]) ++
        Symbol.blank :: (List.replicate yt.length Symbol.blank ++ [Symbol.mark]),
        Symbol.blank, []⟩ : Tape)
    (⟨((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]) ++
        Symbol.blank :: (List.replicate yt.length Symbol.blank ++ [Symbol.mark]),
        Symbol.mark, []⟩ : Tape)
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    0 _
    (fun i hi => ⟨⟨0, by omega⟩, by cases i with | zero => rfl | succ n => omega⟩)
    (congrArg Config.state (step_writeAndHalt Symbol.mark Direction.stay _))
    (congrArg Config.tape (step_writeAndHalt Symbol.mark Direction.stay _))
    (congrArg Config.state hFGH.1)
    (congrArg Config.tape hFGH.1)
    (fun i hi => hFGH.2 i (by omega))
  -- ===== DEFGH = seq walkRightToBlank EFGH, from t3 =====
  have hDEFGH := steps_seq_chain_full walkRightToBlank
    (seq (writeAndHalt Symbol.mark Direction.stay)
      (seq walkLeftToBlank (seq moveRightOnce moveRightOnce)))
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: pairsOf yt⟩ : Tape)
    (⟨((pairsOf yt).reverse ++ [Symbol.mark] ++ [y] ++ [Symbol.mark]) ++
        Symbol.blank :: (List.replicate yt.length Symbol.blank ++ [Symbol.mark]),
        Symbol.blank, []⟩ : Tape)
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    ((Symbol.mark :: pairsOf yt).length + 1) _
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToBlank_running_at i
        (Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]))
        (Symbol.mark :: pairsOf yt) y h_y h_right_D hi⟩)
    (walkRightToBlank_acceptsAt (Symbol.mark :: pairsOf yt) h_y h_right_D)
    ((walkRightToBlank_tape_at (Symbol.mark :: pairsOf yt) h_y h_right_D).trans
      (by simp [List.reverse_cons, List.replicate_succ, List.append_assoc]))
    (congrArg Config.state hEFGH.1)
    (congrArg Config.tape hEFGH.1)
    (fun i hi => hEFGH.2 i (by omega))
  -- ===== CDEFGH = seq moveRightOnce DEFGH, from t2 =====
  have hCDEFGH := steps_seq_chain_full moveRightOnce
    (seq walkRightToBlank (seq (writeAndHalt Symbol.mark Direction.stay)
      (seq walkLeftToBlank (seq moveRightOnce moveRightOnce))))
    (⟨List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark,
        pairsOf (y :: yt)⟩ : Tape)
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: pairsOf yt⟩ : Tape)
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    0 _
    (fun i hi => ⟨⟨0, by omega⟩, by cases i with | zero => rfl | succ n => omega⟩)
    (congrArg Config.state (step_moveRightOnce _))
    ((congrArg Config.tape (step_moveRightOnce _)).trans
      (by simp [Tape.moveRight, pairsOf]))
    (congrArg Config.state hDEFGH.1)
    (congrArg Config.tape hDEFGH.1)
    (fun i hi => hDEFGH.2 i (by omega))
  -- ===== BCDEFGH = seq walkRightToNonblank CDEFGH, from t1 =====
  have hBCDEFGH := steps_seq_chain_full walkRightToNonblank
    (seq moveRightOnce (seq walkRightToBlank (seq (writeAndHalt Symbol.mark Direction.stay)
      (seq walkLeftToBlank (seq moveRightOnce moveRightOnce)))))
    (⟨[Symbol.mark], Symbol.blank,
        List.replicate yt.length Symbol.blank ++ [Symbol.mark] ++ pairsOf (y :: yt)⟩ : Tape)
    (⟨List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark], Symbol.mark,
        pairsOf (y :: yt)⟩ : Tape)
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    (yt.length + 1) _
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToNonblank_running_at i [Symbol.mark]
        yt.length Symbol.mark (pairsOf (y :: yt)) h_mark hi⟩)
    (walkRightToNonblank_acceptsAt yt.length Symbol.mark (pairsOf (y :: yt)) h_mark)
    (walkRightToNonblank_tape_at yt.length Symbol.mark (pairsOf (y :: yt)) h_mark)
    (congrArg Config.state hCDEFGH.1)
    (congrArg Config.tape hCDEFGH.1)
    (fun i hi => hCDEFGH.2 i (by omega))
  -- ===== ABCDEFGH = seq moveRightOnce BCDEFGH = p3aPrelude, from t0 =====
  have hABCDEFGH := steps_seq_chain_full moveRightOnce
    (seq walkRightToNonblank (seq moveRightOnce (seq walkRightToBlank
      (seq (writeAndHalt Symbol.mark Direction.stay)
        (seq walkLeftToBlank (seq moveRightOnce moveRightOnce))))))
    (⟨[], Symbol.mark, List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]
        ++ pairsOf (y :: yt)⟩ : Tape)
    (⟨[Symbol.mark], Symbol.blank,
        List.replicate yt.length Symbol.blank ++ [Symbol.mark] ++ pairsOf (y :: yt)⟩ : Tape)
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]), y,
        Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    0 _
    (fun i hi => ⟨⟨0, by omega⟩, by cases i with | zero => rfl | succ n => omega⟩)
    (congrArg Config.state (step_moveRightOnce _))
    ((congrArg Config.tape (step_moveRightOnce _)).trans
      (by simp [Tape.moveRight, List.replicate_succ, List.cons_append, List.append_assoc]))
    (congrArg Config.state hBCDEFGH.1)
    (congrArg Config.tape hBCDEFGH.1)
    (fun i hi => hBCDEFGH.2 i (by omega))
  refine ⟨_, hABCDEFGH.1, ?_⟩
  intro i hi
  exact hABCDEFGH.2 i (by omega)

-- ============================================================================
-- Section 68: loop running invariant (single iteration) + phase1 running
-- ============================================================================

/-- **One loop iteration keeps the loop running.** If `body` runs for all
    `i ≤ j`, never triggers the exit clause, and halt-accepts at step `j+1`,
    then `loop_with_exit body exit_sym` is *running* at every step `i ≤ j+1`
    (it mirrors `body` for `i ≤ j`, then redirects to `body.start` at `j+1`
    rather than halting). The reusable bridge for proving a whole loop's
    running invariant across iterations. -/
theorem loop_with_exit_running_single {n : Nat} (body : TM n)
    (exit_sym : Symbol) (cfg : Config n) (j : Nat)
    (h_run : ∀ i ≤ j, ∃ q, (steps body cfg i).state = MachineState.running q)
    (h_noexit : ∀ i ≤ j, ¬ ((steps body cfg i).state =
        MachineState.running body.start ∧ (steps body cfg i).tape.read = exit_sym))
    (h_acc : (steps body cfg (j + 1)).state = MachineState.halted HaltState.accept) :
    ∀ i ≤ j + 1, ∃ q,
      (steps (loop_with_exit body exit_sym) cfg i).state = MachineState.running q := by
  intro i hi
  rcases Nat.lt_or_eq_of_le hi with h | h
  · have hij : i ≤ j := Nat.lt_succ_iff.mp h
    rw [steps_loop_with_exit_match body exit_sym cfg i
        (fun i' hi' => h_run i' (by omega))
        (fun i' hi' => h_noexit i' (by omega))]
    exact h_run i hij
  · subst h
    rw [loop_with_exit_runs_body_then_loops body exit_sym cfg j h_run h_noexit h_acc]
    exact ⟨body.start, rfl⟩

/-- **Phase-1 outer loop running invariant** (companion to `phase1Loop_run`).
    For the same step count `M`, the loop is *running* at every step `i < M`
    — proven by the same induction, using `loop_with_exit_running_single`
    for each iteration's first `N+1` steps and the IH for the tail. -/
theorem phase1Loop_running : ∀ (bits : List Symbol) (c : Nat) (S : List Symbol),
    (∀ v ∈ bits, v = Symbol.zero ∨ v = Symbol.one) → (∀ s ∈ S, s ≠ Symbol.blank) →
    ∃ M, steps phase1Loop
        ⟨MachineState.running phase1OuterLoopBody.start,
          (match bits with
           | [] => ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩
           | v :: rest => ⟨rest ++ [Symbol.mark], v,
               List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩)⟩ M
      = ⟨MachineState.halted HaltState.accept,
          ⟨[], Symbol.mark, List.replicate (c + bits.length) Symbol.blank ++ [Symbol.mark]
            ++ (S ++ pairsOf bits)⟩⟩
    ∧ (∀ i < M, ∃ q, (steps phase1Loop
        ⟨MachineState.running phase1OuterLoopBody.start,
          (match bits with
           | [] => ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩
           | v :: rest => ⟨rest ++ [Symbol.mark], v,
               List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩)⟩ i).state
        = MachineState.running q) := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  intro bits
  induction bits with
  | nil =>
      intro c S _ _
      refine ⟨1, ?_, ?_⟩
      · unfold phase1Loop
        show step (loop_with_exit phase1OuterLoopBody Symbol.mark)
          ⟨MachineState.running phase1OuterLoopBody.start,
            ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ = _
        rw [step_loop_with_exit_exit phase1OuterLoopBody Symbol.mark
          ⟨[], Symbol.mark, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩ rfl]
        simp [pairsOf]
      · intro i hi
        have : i = 0 := by omega
        subst this
        exact ⟨phase1OuterLoopBody.start, rfl⟩
  | cons v rest ih =>
      intro c S h_bits h_S
      have h_v : v = Symbol.zero ∨ v = Symbol.one := h_bits v (by simp)
      have h_rest : ∀ w ∈ rest, w = Symbol.zero ∨ w = Symbol.one :=
        fun w hw => h_bits w (List.mem_cons_of_mem v hw)
      have h_v_nb : v ≠ Symbol.blank := by rcases h_v with rfl | rfl <;> decide
      have h_S' : ∀ s ∈ S ++ [v, Symbol.mark], s ≠ Symbol.blank := by
        intro s hs
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hs
        rcases hs with h | rfl | rfl
        · exact h_S s h
        · exact h_v_nb
        · exact h_mark
      cases rest with
      | nil =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ := phase1Body_run v Symbol.mark [] S c h_v h_mark h_S
          obtain ⟨M', hM'halt, hM'run⟩ := ih (c + 1) (S ++ [v, Symbol.mark]) h_rest h_S'
          have h_iter : steps phase1Loop
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ (N + 1)
              = ⟨MachineState.running phase1OuterLoopBody.start,
                  ⟨[], Symbol.mark, List.replicate (c + 1) Symbol.blank ++ [Symbol.mark]
                    ++ (S ++ [v, Symbol.mark])⟩⟩ := by
            unfold phase1Loop
            rw [loop_with_exit_runs_body_then_loops phase1OuterLoopBody Symbol.mark
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)]
            congr 1
            exact (congrArg Config.tape hcfg).trans (by simp [List.append_assoc])
          refine ⟨(N + 1) + M', ?_, ?_⟩
          · rw [steps_add, h_iter]
            refine hM'halt.trans ?_
            simp [pairsOf, List.append_assoc] <;> omega
          · intro i hi
            rcases Nat.lt_or_ge i (N + 1) with hlt | hge
            · exact loop_with_exit_running_single phase1OuterLoopBody Symbol.mark
                ⟨MachineState.running phase1OuterLoopBody.start,
                  ⟨[] ++ [Symbol.mark], v, List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
                N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg) i (by omega)
            · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
              rw [steps_add, h_iter]
              exact hM'run i' (by omega)
      | cons r rest' =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ :=
            phase1Body_run v r (rest' ++ [Symbol.mark]) S c h_v
              (by rcases h_rest r (by simp) with rfl | rfl <;> decide) h_S
          obtain ⟨M', hM'halt, hM'run⟩ := ih (c + 1) (S ++ [v, Symbol.mark]) h_rest h_S'
          have h_iter : steps phase1Loop
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨(r :: rest') ++ [Symbol.mark], v,
                  List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩ (N + 1)
              = ⟨MachineState.running phase1OuterLoopBody.start,
                  ⟨rest' ++ [Symbol.mark], r, List.replicate (c + 1) Symbol.blank ++ [Symbol.mark]
                    ++ (S ++ [v, Symbol.mark])⟩⟩ := by
            unfold phase1Loop
            rw [loop_with_exit_runs_body_then_loops phase1OuterLoopBody Symbol.mark
              ⟨MachineState.running phase1OuterLoopBody.start,
                ⟨(r :: rest') ++ [Symbol.mark], v,
                  List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
              N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)]
            congr 1
            exact (congrArg Config.tape hcfg).trans (by simp [List.append_assoc])
          refine ⟨(N + 1) + M', ?_, ?_⟩
          · rw [steps_add, h_iter]
            refine hM'halt.trans ?_
            simp [pairsOf, List.append_assoc] <;> omega
          · intro i hi
            rcases Nat.lt_or_ge i (N + 1) with hlt | hge
            · exact loop_with_exit_running_single phase1OuterLoopBody Symbol.mark
                ⟨MachineState.running phase1OuterLoopBody.start,
                  ⟨(r :: rest') ++ [Symbol.mark], v,
                    List.replicate c Symbol.blank ++ [Symbol.mark] ++ S⟩⟩
                N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg) i (by omega)
            · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
              rw [steps_add, h_iter]
              exact hM'run i' (by omega)

/-- **`phase1` full run with running invariant.** Strengthens `phase1_tape`
    with the running clause (needed to make `phase1` the left machine `M₁` in
    a `seq` composition — `steps_seq_chain_*` requires `M₁`'s running
    invariant). Composes `phase1Setup_run` and `phase1Loop_running` via
    `steps_seq_chain_full`. -/
theorem phase1_run (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) :
    ∃ N, steps phase1 ⟨MachineState.running phase1.start, initTape (b :: rest)⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨[], Symbol.mark, List.replicate (rest.length + 1) Symbol.blank ++ [Symbol.mark]
              ++ pairsOf ((b :: rest).map bitToSymbol).reverse⟩⟩
      ∧ (∀ i < N, ∃ q, (steps phase1
          ⟨MachineState.running phase1.start, initTape (b :: rest)⟩ i).state
          = MachineState.running q) := by
  obtain ⟨hrun, hacc, htape⟩ := phase1Setup_run b rest
  obtain ⟨v, rest_b, hys⟩ : ∃ v rest_b, ((b :: rest).map bitToSymbol).reverse = v :: rest_b := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exfalso; have hl := congrArg List.length h
             simp [List.length_reverse, List.length_map] at hl
    | cons v rest_b => exact ⟨v, rest_b, rfl⟩
  have hbits : ∀ w ∈ v :: rest_b, w = Symbol.zero ∨ w = Symbol.one := by
    rw [← hys]; intro w hw
    rw [List.mem_reverse, List.mem_map] at hw
    obtain ⟨b', _, rfl⟩ := hw; cases b' <;> simp [bitToSymbol]
  obtain ⟨M, hMhalt, hMrun⟩ := phase1Loop_running (v :: rest_b) 0 [] hbits (by intro s hs; simp at hs)
  have htD : (⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark, []⟩ : Tape).moveLeft
           = ⟨rest_b ++ [Symbol.mark], v, [Symbol.mark]⟩ := by
    rw [hys]; simp [Tape.moveLeft]
  have hchain := steps_seq_chain_full phase1Setup phase1Loop
    (initTape (b :: rest))
    (⟨rest_b ++ [Symbol.mark], v, [Symbol.mark]⟩ : Tape)
    (⟨[], Symbol.mark, List.replicate (0 + (v :: rest_b).length) Symbol.blank ++ [Symbol.mark]
        ++ ([] ++ pairsOf (v :: rest_b))⟩ : Tape)
    (rest.length + 4) M
    hrun
    (by rw [show rest.length + 4 + 1 = rest.length + 5 from by omega]; exact hacc)
    (by rw [show rest.length + 4 + 1 = rest.length + 5 from by omega, htape, htD])
    (congrArg Config.state hMhalt)
    (congrArg Config.tape hMhalt)
    (fun i hi => hMrun i hi)
  refine ⟨(rest.length + 4) + 1 + M, ?_, ?_⟩
  · refine hchain.1.trans ?_
    congr 1
    rw [← hys]
    simp [List.length_reverse, List.length_map]
  · intro i hi
    exact hchain.2 i (by omega)

/-- **p3aLoop running invariant** (companion to `p3aLoop_run`). Same step
    count `M`, running at every step `i < M`. Mirrors `p3aLoop_run`'s
    induction with `loop_with_exit_running_single` per iteration. -/
theorem p3aLoop_running : ∀ (bs : List Symbol) (cs : Nat) (emitted : List Symbol),
    (∀ v ∈ bs, v = Symbol.zero ∨ v = Symbol.one) → (∀ s ∈ emitted, s ≠ Symbol.blank) →
    ∃ M, steps p3aLoop
        ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
          (match bs with
           | [] => ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]),
               Symbol.mark, []⟩
           | v :: rest => ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
               (emitted ++ List.replicate (v :: rest).length Symbol.blank ++ [Symbol.mark]),
               v, Symbol.mark :: (pairsOf rest ++ [Symbol.mark])⟩)⟩ M
      = ⟨MachineState.halted HaltState.accept,
          ⟨List.replicate (cs + 2 * bs.length) Symbol.blank ++
            Symbol.mark :: (emitted ++ bs ++ [Symbol.mark]), Symbol.mark, []⟩⟩
    ∧ (∀ i < M, ∃ q, (steps p3aLoop
        ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
          (match bs with
           | [] => ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]),
               Symbol.mark, []⟩
           | v :: rest => ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
               (emitted ++ List.replicate (v :: rest).length Symbol.blank ++ [Symbol.mark]),
               v, Symbol.mark :: (pairsOf rest ++ [Symbol.mark])⟩)⟩ i).state
        = MachineState.running q) := by
  have h_mark : Symbol.mark ≠ Symbol.blank := by decide
  intro bs
  induction bs with
  | nil =>
      intro cs emitted _ _
      refine ⟨1, ?_, ?_⟩
      · unfold p3aLoop
        show step (loop_with_exit (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark)
          ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
            ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]), Symbol.mark, []⟩⟩ = _
        rw [step_loop_with_exit_exit (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark
          ⟨List.replicate cs Symbol.blank ++ Symbol.mark :: (emitted ++ [Symbol.mark]), Symbol.mark, []⟩ rfl]
        simp
      · intro i hi
        have : i = 0 := by omega
        subst this
        exact ⟨_, rfl⟩
  | cons v rest ih =>
      intro cs emitted h_bits h_emitted
      have h_v : v = Symbol.zero ∨ v = Symbol.one := h_bits v (by simp)
      have h_rest : ∀ w ∈ rest, w = Symbol.zero ∨ w = Symbol.one :=
        fun w hw => h_bits w (List.mem_cons_of_mem v hw)
      have h_v_nb : v ≠ Symbol.blank := by rcases h_v with rfl | rfl <;> decide
      have h_emitted' : ∀ s ∈ emitted ++ [v], s ≠ Symbol.blank := by
        intro s hs; rw [List.mem_append] at hs
        rcases hs with h | h
        · exact h_emitted s h
        · simp only [List.mem_singleton] at h; rw [h]; exact h_v_nb
      cases rest with
      | nil =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ := p3aBody_run v Symbol.mark cs 0 emitted [] h_v h_emitted h_mark
          obtain ⟨M', hM'halt, hM'run⟩ := ih (cs + 2) (emitted ++ [v]) h_rest h_emitted'
          have h_iter : steps p3aLoop
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate ([v] : List Symbol).length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩ (N + 1)
              = ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                  ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark :: ((emitted ++ [v]) ++ [Symbol.mark]),
                    Symbol.mark, []⟩⟩ := by
            unfold p3aLoop
            rw [loop_with_exit_runs_body_then_loops (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
                Symbol.mark
                ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                  ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                      (emitted ++ List.replicate ([v] : List Symbol).length Symbol.blank ++ [Symbol.mark]),
                    v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩
                N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)]
            congr 1
            exact (congrArg Config.tape hcfg).trans (by simp [List.append_assoc])
          refine ⟨(N + 1) + M', ?_, ?_⟩
          · rw [steps_add, h_iter]
            refine hM'halt.trans ?_
            simp [List.append_assoc] <;> omega
          · intro i hi
            rcases Nat.lt_or_ge i (N + 1) with hlt | hge
            · exact loop_with_exit_running_single
                (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark
                ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                  ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                      (emitted ++ List.replicate ([v] : List Symbol).length Symbol.blank ++ [Symbol.mark]),
                    v, Symbol.mark :: (pairsOf [] ++ [Symbol.mark])⟩⟩
                N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg) i (by omega)
            · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
              rw [steps_add, h_iter]
              exact hM'run i' (by omega)
      | cons w rest' =>
          obtain ⟨N, hcfg, hrun, hnoexit⟩ := p3aBody_run v w cs (rest'.length + 1)
            emitted (Symbol.mark :: (pairsOf rest' ++ [Symbol.mark])) h_v h_emitted
            (by rcases h_rest w (by simp) with rfl | rfl <;> decide)
          obtain ⟨M', hM'halt, hM'run⟩ := ih (cs + 2) (emitted ++ [v]) h_rest h_emitted'
          have h_iter : steps p3aLoop
              ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                    (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                  v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩ (N + 1)
              = ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                  ⟨List.replicate (cs + 2) Symbol.blank ++ Symbol.mark ::
                      ((emitted ++ [v]) ++ List.replicate (w :: rest').length Symbol.blank ++ [Symbol.mark]),
                    w, Symbol.mark :: (pairsOf rest' ++ [Symbol.mark])⟩⟩ := by
            unfold p3aLoop
            rw [loop_with_exit_runs_body_then_loops (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one))
                Symbol.mark
                ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                  ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                      (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                    v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩
                N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg)]
            congr 1
            exact (congrArg Config.tape hcfg).trans (by simp [List.replicate_succ, List.append_assoc])
          refine ⟨(N + 1) + M', ?_, ?_⟩
          · rw [steps_add, h_iter]
            refine hM'halt.trans ?_
            simp [List.append_assoc] <;> omega
          · intro i hi
            rcases Nat.lt_or_ge i (N + 1) with hlt | hge
            · exact loop_with_exit_running_single
                (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)) Symbol.mark
                ⟨MachineState.running (dispatch_by_bit (p3aBody Symbol.zero) (p3aBody Symbol.one)).start,
                  ⟨List.replicate cs Symbol.blank ++ Symbol.mark ::
                      (emitted ++ List.replicate (v :: w :: rest').length Symbol.blank ++ [Symbol.mark]),
                    v, Symbol.mark :: (pairsOf (w :: rest') ++ [Symbol.mark])⟩⟩
                N (by exact hrun) (by exact hnoexit) (by exact congrArg Config.state hcfg) i (by omega)
            · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
              rw [steps_add, h_iter]
              exact hM'run i' (by omega)

/-- **Compose two full runs through a `seq`.** If `M₁` halt-accepts at tape
    `tmid` (running throughout) and `M₂` halt-accepts at `tfin` from `tmid`
    (running throughout), then `seq M₁ M₂` halt-accepts at `tfin`, running
    throughout. The reusable seq-composition bridge in `∃ N, halt ∧ running`
    form, so big pipelines chain without juggling explicit step counts. -/
theorem seq_run_compose {n m : Nat} (M₁ : TM n) (M₂ : TM m) (t tmid tfin : Tape)
    (h1 : ∃ N, steps M₁ ⟨MachineState.running M₁.start, t⟩ N
            = ⟨MachineState.halted HaltState.accept, tmid⟩
          ∧ ∀ i < N, ∃ q, (steps M₁ ⟨MachineState.running M₁.start, t⟩ i).state
            = MachineState.running q)
    (h2 : ∃ K, steps M₂ ⟨MachineState.running M₂.start, tmid⟩ K
            = ⟨MachineState.halted HaltState.accept, tfin⟩
          ∧ ∀ i < K, ∃ q, (steps M₂ ⟨MachineState.running M₂.start, tmid⟩ i).state
            = MachineState.running q) :
    ∃ P, steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ P
          = ⟨MachineState.halted HaltState.accept, tfin⟩
        ∧ ∀ i < P, ∃ q, (steps (seq M₁ M₂)
            ⟨MachineState.running (seq M₁ M₂).start, t⟩ i).state = MachineState.running q := by
  obtain ⟨N, hN, hNrun⟩ := h1
  obtain ⟨K, hK, hKrun⟩ := h2
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := by
    cases N with
    | zero => rw [steps_zero] at hN; simp at hN
    | succ j => exact ⟨j, rfl⟩
  have hchain := steps_seq_chain_full M₁ M₂ t tmid tfin j K
    (fun i hi => hNrun i (by omega))
    (congrArg Config.state hN)
    (congrArg Config.tape hN)
    (congrArg Config.state hK)
    (congrArg Config.tape hK)
    hKrun
  refine ⟨j + 1 + K, hchain.1, ?_⟩
  intro i hi
  exact hchain.2 i (by omega)

/-- **Phase 3a, full run.** `phase3a = seq phase1 (seq p3aPrelude p3aLoop)`.
    From `initTape (b :: rest)` it halt-accepts (running throughout) with the
    reconstructed input layout `M_s · x · M_d · B^{2n} · M_e`, i.e. the
    scratch list `ys = reverse (map bitToSymbol (b::rest))` reproduced between
    a sentinel `mark` and an end `mark`, preceded by `2·ys.length` blanks.
    Assembled from `phase1_run`, `p3aPrelude_run`, `p3aLoop_running` via
    `seq_run_compose`. -/
theorem phase3a_run (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) :
    ∃ N, steps phase3a ⟨MachineState.running phase3a.start, initTape (b :: rest)⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨List.replicate (2 * (((b :: rest).map bitToSymbol).reverse).length) Symbol.blank ++
              Symbol.mark :: (((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark]),
              Symbol.mark, []⟩⟩
      ∧ (∀ i < N, ∃ q, (steps phase3a
          ⟨MachineState.running phase3a.start, initTape (b :: rest)⟩ i).state
          = MachineState.running q) := by
  obtain ⟨y, yt, hys⟩ : ∃ y yt, ((b :: rest).map bitToSymbol).reverse = y :: yt := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exfalso; have hl := congrArg List.length h
             simp [List.length_reverse, List.length_map] at hl
    | cons y yt => exact ⟨y, yt, rfl⟩
  have h_ys_bits : ∀ w ∈ y :: yt, w = Symbol.zero ∨ w = Symbol.one := by
    rw [← hys]; intro w hw
    rw [List.mem_reverse, List.mem_map] at hw
    obtain ⟨b', _, rfl⟩ := hw; cases b' <;> simp [bitToSymbol]
  have hlen : rest.length = yt.length := by
    have hl := congrArg List.length hys
    simp [List.length_reverse, List.length_map] at hl
    omega
  -- inner = seq p3aPrelude p3aLoop, from the phase-1 sentinel layout
  have hInner := seq_run_compose p3aPrelude p3aLoop
    (⟨[], Symbol.mark, List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]
        ++ pairsOf (y :: yt)⟩ : Tape)
    (⟨Symbol.mark :: (List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]),
        y, Symbol.mark :: (pairsOf yt ++ [Symbol.mark])⟩ : Tape)
    (⟨List.replicate (0 + 2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ([] ++ (y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
    (p3aPrelude_run y yt h_ys_bits)
    (p3aLoop_running (y :: yt) 0 [] h_ys_bits (by intro s hs; simp at hs))
  -- outer = seq phase1 inner = phase3a
  have hP1 := phase1_run b rest
  rw [hys, hlen] at hP1
  have hOuter := seq_run_compose phase1 (seq p3aPrelude p3aLoop)
    (initTape (b :: rest))
    (⟨[], Symbol.mark, List.replicate (yt.length + 1) Symbol.blank ++ [Symbol.mark]
        ++ pairsOf (y :: yt)⟩ : Tape)
    (⟨List.replicate (0 + 2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ([] ++ (y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
    hP1 hInner
  obtain ⟨P, hPhalt, hPrun⟩ := hOuter
  refine ⟨P, ?_, ?_⟩
  · refine hPhalt.trans ?_
    rw [← hys]
    simp [List.append_assoc]
  · exact hPrun

-- ============================================================================
-- Section 69: phase3b1 / seedC run-form composition
-- ============================================================================

/-- Package a machine's `(acceptsAt, tape_at, running)` triple at a known step
    count `K` into the `∃ N, halt ∧ running` form consumed by
    `seq_run_compose`. -/
theorem run_of_parts {n : Nat} (M : TM n) (c : Config n) (K : Nat) (t : Tape)
    (hs : (steps M c K).state = MachineState.halted HaltState.accept)
    (ht : (steps M c K).tape = t)
    (hr : ∀ i < K, ∃ q, (steps M c i).state = MachineState.running q) :
    ∃ N, steps M c N = ⟨MachineState.halted HaltState.accept, t⟩
       ∧ (∀ i < N, ∃ q, (steps M c i).state = MachineState.running q) :=
  ⟨K, by rw [show steps M c K = ⟨(steps M c K).state, (steps M c K).tape⟩ from rfl, hs, ht], hr⟩

/-- Package a one-step machine (`step M ⟨running start, t⟩ = ⟨accept, tout⟩`)
    into the `∃ N, halt ∧ running` form. -/
theorem run_of_step {n : Nat} (M : TM n) (t tout : Tape)
    (hstep : step M ⟨MachineState.running M.start, t⟩ = ⟨MachineState.halted HaltState.accept, tout⟩) :
    ∃ N, steps M ⟨MachineState.running M.start, t⟩ N
          = ⟨MachineState.halted HaltState.accept, tout⟩
       ∧ (∀ i < N, ∃ q, (steps M ⟨MachineState.running M.start, t⟩ i).state
          = MachineState.running q) :=
  ⟨1, hstep, fun i hi => ⟨M.start, by cases i with | zero => rfl | succ n => omega⟩⟩

/-- **`resetDecrement` run-form.** From state 0 with head on the leading `blank`
    of `[blank, zero] ++ pre` (`pre` all `blank`/`zero`) up to a `mark`: after
    `pre.length + 3` steps it halts on the mark, the first zero consumed
    (`→ blank`), the rest `flipZO`-reset. Packages `resetDecrement_tape` +
    `resetDecrement_running` via `run_of_parts`. -/
theorem resetDecrement_run (pre L rest : List Symbol)
    (h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero) :
    ∃ N, steps resetDecrement
        ⟨MachineState.running resetDecrement.start, ⟨L, Symbol.blank, Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨(pre.map flipZO).reverse ++ Symbol.blank :: Symbol.blank :: L, Symbol.mark, rest⟩⟩
    ∧ (∀ i < N, ∃ q, (steps resetDecrement
        ⟨MachineState.running resetDecrement.start, ⟨L, Symbol.blank, Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩ i).state
        = MachineState.running q) :=
  run_of_parts resetDecrement
    ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩
    (pre.length + 3) ⟨(pre.map flipZO).reverse ++ Symbol.blank :: Symbol.blank :: L, Symbol.mark, rest⟩
    (by rw [resetDecrement_tape pre L rest h_pre])
    (by rw [resetDecrement_tape pre L rest h_pre])
    (resetDecrement_running pre L rest h_pre)

/-- Generalized `resetDecrement` tape post-condition with a `lead` of leading
    `blank`s before the first `zero`. State 0 skips every leading blank (incl.
    the head), consumes the first `zero` (→ blank), then `flipZO`-resets `pre`,
    halting on the `mark`. Induct on `lead`; base case = `resetDecrement_tape`. -/
theorem resetDecrement_tape_lead (lead : List Symbol) :
    ∀ (pre L rest : List Symbol)
      (_h_lead : ∀ s ∈ lead, s = Symbol.blank)
      (_h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero),
    steps resetDecrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨L, Symbol.blank, lead ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩
        (lead.length + (pre.length + 3))
      = ⟨MachineState.halted HaltState.accept,
          ⟨(pre.map flipZO).reverse ++ Symbol.blank :: Symbol.blank :: (lead.reverse ++ L),
            Symbol.mark, rest⟩⟩ := by
  induction lead with
  | nil =>
      intro pre L rest _ h_pre
      simpa using resetDecrement_tape pre L rest h_pre
  | cons b bs ih =>
      intro pre L rest h_lead h_pre
      have hb : b = Symbol.blank := h_lead b (by simp)
      have hbs : ∀ s ∈ bs, s = Symbol.blank := fun s hs => h_lead s (by simp [hs])
      show steps resetDecrement
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨L, Symbol.blank, (b :: bs) ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩
          (bs.length + 1 + (pre.length + 3)) = _
      rw [show bs.length + 1 + (pre.length + 3) = 1 + (bs.length + (pre.length + 3)) from by omega,
          steps_add]
      change steps resetDecrement
          (step resetDecrement
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨L, Symbol.blank, b :: (bs ++ Symbol.zero :: pre ++ Symbol.mark :: rest)⟩⟩)
          (bs.length + (pre.length + 3)) = _
      rw [step_resetDecrement_0_blank ⟨L, Symbol.blank, b :: (bs ++ Symbol.zero :: pre ++ Symbol.mark :: rest)⟩ rfl]
      have hm : (⟨L, Symbol.blank, b :: (bs ++ Symbol.zero :: pre ++ Symbol.mark :: rest)⟩ : Tape).moveRight
              = ⟨Symbol.blank :: L, b, bs ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩ := by
        simp [Tape.moveRight]
      rw [hm, hb]
      rw [ih pre (Symbol.blank :: L) rest hbs h_pre]
      simp [List.reverse_cons, List.append_assoc]

/-- Running invariant for the leading-blank generalization (mirrors
    `resetDecrement_running`). -/
theorem resetDecrement_running_lead (lead : List Symbol) :
    ∀ (pre L rest : List Symbol)
      (_h_lead : ∀ s ∈ lead, s = Symbol.blank)
      (_h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero)
      (i : Nat), i < lead.length + (pre.length + 3) →
    ∃ q, (steps resetDecrement
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨L, Symbol.blank, lead ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩ i).state
        = MachineState.running q := by
  induction lead with
  | nil =>
      intro pre L rest _ h_pre i hi
      simpa using resetDecrement_running pre L rest h_pre i (by simpa using hi)
  | cons b bs ih =>
      intro pre L rest h_lead h_pre i hi
      have hb : b = Symbol.blank := h_lead b (by simp)
      have hbs : ∀ s ∈ bs, s = Symbol.blank := fun s hs => h_lead s (by simp [hs])
      rcases i with _ | k
      · exact ⟨_, rfl⟩
      · rw [show k + 1 = 1 + k from by omega, steps_add]
        change ∃ q, (steps resetDecrement
            (step resetDecrement
              ⟨MachineState.running ⟨0, by omega⟩,
                ⟨L, Symbol.blank, (b :: bs) ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩) k).state
            = MachineState.running q
        rw [show (b :: bs) ++ Symbol.zero :: pre ++ Symbol.mark :: rest
              = b :: (bs ++ Symbol.zero :: pre ++ Symbol.mark :: rest) from rfl,
            step_resetDecrement_0_blank ⟨L, Symbol.blank, b :: (bs ++ Symbol.zero :: pre ++ Symbol.mark :: rest)⟩ rfl]
        have hm : (⟨L, Symbol.blank, b :: (bs ++ Symbol.zero :: pre ++ Symbol.mark :: rest)⟩ : Tape).moveRight
                = ⟨Symbol.blank :: L, b, bs ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩ := by
          simp [Tape.moveRight]
        rw [hm, hb]
        exact ih pre (Symbol.blank :: L) rest hbs h_pre k (by simp at hi ⊢; omega)

/-- **Generalized `resetDecrement` run-form** (leading-blank skip). From state 0
    with head on the first of `lead` leading `blank`s, then the first `zero` and
    `pre` (all `blank`/`zero`) up to `mark`: skip `lead`, consume the first
    `zero`, `flipZO`-reset `pre`, halt on `mark`. Generalizes `resetDecrement_run`
    (the `lead = []` case). Used per outer-loop round (cb grows by `blank::g`). -/
theorem resetDecrement_run_lead (lead pre L rest : List Symbol)
    (h_lead : ∀ s ∈ lead, s = Symbol.blank)
    (h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero) :
    ∃ N, steps resetDecrement
        ⟨MachineState.running resetDecrement.start,
          ⟨L, Symbol.blank, lead ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨(pre.map flipZO).reverse ++ Symbol.blank :: Symbol.blank :: (lead.reverse ++ L),
            Symbol.mark, rest⟩⟩
    ∧ (∀ i < N, ∃ q, (steps resetDecrement
        ⟨MachineState.running resetDecrement.start,
          ⟨L, Symbol.blank, lead ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩ i).state
        = MachineState.running q) :=
  run_of_parts resetDecrement
    ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.blank, lead ++ Symbol.zero :: pre ++ Symbol.mark :: rest⟩⟩
    (lead.length + (pre.length + 3))
    ⟨(pre.map flipZO).reverse ++ Symbol.blank :: Symbol.blank :: (lead.reverse ++ L), Symbol.mark, rest⟩
    (by rw [resetDecrement_tape_lead lead pre L rest h_lead h_pre])
    (by rw [resetDecrement_tape_lead lead pre L rest h_lead h_pre])
    (resetDecrement_running_lead lead pre L rest h_lead h_pre)

/-- **`sweepGap` full run** (config + running). From state 0 on the rightmost
    of `2(g+1)` gap blanks (head + `2g+1` more left) before the delim `mark`,
    after `2g+3` steps it halts on the delim having deposited `g+1` ones. -/
theorem sweepGap_run (g : Nat) : ∀ (rest R : List Symbol),
    ∃ N, steps sweepGap
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank, R⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨rest, Symbol.mark, gapPat (g + 1) ++ R⟩⟩
    ∧ (∀ i < N, ∃ q, (steps sweepGap
        ⟨MachineState.running ⟨0, by omega⟩,
          ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank, R⟩⟩ i).state
        = MachineState.running q) := by
  induction g with
  | zero =>
      intro rest R
      have hrep : List.replicate (2 * 0 + 1) Symbol.blank ++ Symbol.mark :: rest
                = Symbol.blank :: Symbol.mark :: rest := rfl
      refine ⟨3, ?_, ?_⟩
      · rw [hrep]
        show step sweepGap (step sweepGap (step sweepGap
            ⟨MachineState.running ⟨0, by omega⟩, ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩⟩)) = _
        rw [step_sweepGap_0_blank ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩ rfl]
        have hm1 : ((⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩ : Tape).write Symbol.one).moveLeft
                 = ⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ := by simp [Tape.write, Tape.moveLeft]
        rw [hm1, step_sweepGap_1_blank ⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ rfl]
        have hm2 : (⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ : Tape).moveLeft
                 = ⟨rest, Symbol.mark, Symbol.blank :: Symbol.one :: R⟩ := by simp [Tape.moveLeft]
        rw [hm2, step_sweepGap_0_mark ⟨rest, Symbol.mark, Symbol.blank :: Symbol.one :: R⟩ rfl]
        simp [gapPat]
      · intro i hi
        rw [hrep]
        rcases i with _ | _ | _ | i'
        · exact ⟨_, rfl⟩
        · exact ⟨⟨1, by omega⟩, by
            show (step sweepGap ⟨MachineState.running ⟨0, by omega⟩,
                ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩⟩).state = _
            rw [step_sweepGap_0_blank ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩ rfl]⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          show (step sweepGap (step sweepGap ⟨MachineState.running ⟨0, by omega⟩,
              ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩⟩)).state = _
          rw [step_sweepGap_0_blank ⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩ rfl]
          have hm1 : ((⟨Symbol.blank :: Symbol.mark :: rest, Symbol.blank, R⟩ : Tape).write Symbol.one).moveLeft
                   = ⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ := by simp [Tape.write, Tape.moveLeft]
          rw [hm1, step_sweepGap_1_blank ⟨Symbol.mark :: rest, Symbol.blank, Symbol.one :: R⟩ rfl]
        · omega
  | succ g ih =>
      intro rest R
      obtain ⟨N, hN, hNrun⟩ := ih rest (Symbol.blank :: Symbol.one :: R)
      have hrep : List.replicate (2 * (g + 1) + 1) Symbol.blank ++ Symbol.mark :: rest
                = Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest) := by
        rw [show 2 * (g + 1) + 1 = (2 * g + 1) + 1 + 1 from by omega,
            List.replicate_succ, List.replicate_succ]
        rfl
      have hc0 : steps sweepGap
          ⟨MachineState.running ⟨0, by omega⟩,
            ⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
              Symbol.blank, R⟩⟩ 2
        = ⟨MachineState.running ⟨0, by omega⟩,
            ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank,
              Symbol.blank :: Symbol.one :: R⟩⟩ := by
        show step sweepGap (step sweepGap
            ⟨MachineState.running ⟨0, by omega⟩,
              ⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                Symbol.blank, R⟩⟩) = _
        rw [step_sweepGap_0_blank _ rfl]
        have hm1 : ((⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                      Symbol.blank, R⟩ : Tape).write Symbol.one).moveLeft
                 = ⟨Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                     Symbol.blank, Symbol.one :: R⟩ := by simp [Tape.write, Tape.moveLeft]
        rw [hm1, step_sweepGap_1_blank _ rfl]
        have hm2 : (⟨Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                     Symbol.blank, Symbol.one :: R⟩ : Tape).moveLeft
                 = ⟨List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest, Symbol.blank,
                     Symbol.blank :: Symbol.one :: R⟩ := by simp [Tape.moveLeft]
        rw [hm2]
      refine ⟨2 + N, ?_, ?_⟩
      · rw [hrep, steps_add, hc0, hN]
        simp [gapPat, List.append_assoc]
      · intro i hi
        rw [hrep]
        rcases i with _ | _ | i'
        · exact ⟨_, rfl⟩
        · exact ⟨⟨1, by omega⟩, by
            show (step sweepGap ⟨MachineState.running ⟨0, by omega⟩,
                ⟨Symbol.blank :: Symbol.blank :: (List.replicate (2 * g + 1) Symbol.blank ++ Symbol.mark :: rest),
                  Symbol.blank, R⟩⟩).state = _
            rw [step_sweepGap_0_blank _ rfl]⟩
        · rw [show i' + 1 + 1 = 2 + i' from by omega, steps_add, hc0]
          exact hNrun i' (by omega)

/-- **Phase 3b1, full run.** `phase3b1 = seq phase3a (seq moveLeftOnce sweepGap)`.
    From `initTape (b :: rest)` it halt-accepts (running throughout): after
    phase3a's `M_s·x·M_d·B^{2n}·M_e` (head on `M_e`), `moveLeftOnce` steps onto
    the rightmost gap blank and `sweepGap` parity-sweeps the `2n` blanks into
    `n` ones (`gapPat n`), landing on the delim `M_d`. -/
theorem phase3b1_run (b : PNP.Strings.Bit) (rest : List PNP.Strings.Bit) :
    ∃ N, steps phase3b1 ⟨MachineState.running phase3b1.start, initTape (b :: rest)⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨((b :: rest).map bitToSymbol).reverse ++ [Symbol.mark], Symbol.mark,
              gapPat (((b :: rest).map bitToSymbol).reverse).length ++ [Symbol.mark]⟩⟩
      ∧ (∀ i < N, ∃ q, (steps phase3b1
          ⟨MachineState.running phase3b1.start, initTape (b :: rest)⟩ i).state
          = MachineState.running q) := by
  obtain ⟨y, yt, hys⟩ : ∃ y yt, ((b :: rest).map bitToSymbol).reverse = y :: yt := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exfalso; have hl := congrArg List.length h
             simp [List.length_reverse, List.length_map] at hl
    | cons y yt => exact ⟨y, yt, rfl⟩
  -- tapes along the pipeline
  have ht_a := phase3a_run b rest
  rw [hys] at ht_a
  -- t_a = phase3a output, t_mid = sweepGap input, sg_out = sweepGap output
  have hrl : List.replicate (2 * (y :: yt).length) Symbol.blank
           = Symbol.blank :: List.replicate (2 * yt.length + 1) Symbol.blank := by
    rw [show 2 * (y :: yt).length = (2 * yt.length + 1) + 1 from by
      simp only [List.length_cons]; omega]
    rfl
  have hbridge : (⟨List.replicate (2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape).moveLeft
      = ⟨List.replicate (2 * yt.length + 1) Symbol.blank ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]),
          Symbol.blank, [Symbol.mark]⟩ := by
    rw [hrl]; simp [Tape.moveLeft]
  have hMLstep : step moveLeftOnce
      ⟨MachineState.running moveLeftOnce.start,
        ⟨List.replicate (2 * (y :: yt).length) Symbol.blank ++
          Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩⟩
      = ⟨MachineState.halted HaltState.accept,
          ⟨List.replicate (2 * yt.length + 1) Symbol.blank ++
            Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.blank, [Symbol.mark]⟩⟩ :=
    (step_moveLeftOnce _).trans
      (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) hbridge)
  have hInner := seq_run_compose moveLeftOnce sweepGap
    (⟨List.replicate (2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
    (⟨List.replicate (2 * yt.length + 1) Symbol.blank ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]),
        Symbol.blank, [Symbol.mark]⟩ : Tape)
    (⟨(y :: yt) ++ [Symbol.mark], Symbol.mark, gapPat (yt.length + 1) ++ [Symbol.mark]⟩ : Tape)
    (run_of_step moveLeftOnce _ _ hMLstep)
    (sweepGap_run yt.length ((y :: yt) ++ [Symbol.mark]) [Symbol.mark])
  have hOuter := seq_run_compose phase3a (seq moveLeftOnce sweepGap)
    (initTape (b :: rest))
    (⟨List.replicate (2 * (y :: yt).length) Symbol.blank ++
        Symbol.mark :: ((y :: yt) ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
    (⟨(y :: yt) ++ [Symbol.mark], Symbol.mark, gapPat (yt.length + 1) ++ [Symbol.mark]⟩ : Tape)
    ht_a hInner
  obtain ⟨P, hPhalt, hPrun⟩ := hOuter
  refine ⟨P, ?_, ?_⟩
  · refine hPhalt.trans ?_
    rw [← hys]
    congr 2
    rw [hys]; simp [List.length_cons]
  · exact hPrun

-- ============================================================================
-- Section 70: seedC run-form composition (seed counter to c + n)
-- ============================================================================

/-- `gapPat (m+1)` starts with a `blank` and its tail is `mark`-free. -/
theorem gapPat_succ_blank_head : ∀ m,
    ∃ tl, gapPat (m + 1) = Symbol.blank :: tl ∧ (∀ s ∈ tl, s ≠ Symbol.mark) := by
  intro m
  induction m with
  | zero =>
      refine ⟨[Symbol.one], rfl, ?_⟩
      intro s hs; simp only [List.mem_singleton] at hs; rw [hs]; decide
  | succ k ih =>
      obtain ⟨tl, htl, htlmf⟩ := ih
      refine ⟨tl ++ [Symbol.blank, Symbol.one], ?_, ?_⟩
      · show gapPat (k + 1) ++ [Symbol.blank, Symbol.one] = _
        rw [htl]; rfl
      · intro s hs
        rw [List.mem_append] at hs
        rcases hs with h | h
        · exact htlmf s h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> decide

/-- Running invariant skeleton for `addCOnes`: started at state `i` with
    `i + j ≤ c` on `⟨left, h, []⟩`, after `j` steps it is still running. -/
theorem addCOnes_running_aux (c : Nat) : ∀ (j i : Nat) (hle : i + j ≤ c),
    ∀ (left : List Symbol) (h : Symbol),
      ∃ (q : Fin (c + 1)) (left' h' : _),
        steps (addCOnes c) ⟨MachineState.running ⟨i, by omega⟩, ⟨left, h, []⟩⟩ j
          = ⟨MachineState.running q, ⟨left', h', []⟩⟩ := by
  intro j
  induction j with
  | zero => intro i hle left h; exact ⟨⟨i, by omega⟩, left, h, rfl⟩
  | succ k ih =>
      intro i hi left h
      have h_lt : i < c := by omega
      have hstep : steps (addCOnes c) ⟨MachineState.running ⟨i, by omega⟩, ⟨left, h, []⟩⟩ (k + 1)
                 = steps (addCOnes c)
                     ⟨MachineState.running ⟨i + 1, by omega⟩, ⟨Symbol.one :: left, Symbol.blank, []⟩⟩ k := by
        rw [show k + 1 = 1 + k from by omega, steps_add]
        congr 1
        show step (addCOnes c) ⟨MachineState.running ⟨i, by omega⟩, ⟨left, h, []⟩⟩ = _
        rw [step_addCOnes_advance c i h_lt ⟨left, h, []⟩]
        rfl
      rw [hstep]
      exact ih (i + 1) (by omega) (Symbol.one :: left) Symbol.blank

/-- `addCOnes c` running invariant from the start. -/
theorem addCOnes_running (c : Nat) (left : List Symbol) (h : Symbol) :
    ∀ i < c + 1, ∃ q, (steps (addCOnes c)
      ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, []⟩⟩ i).state = MachineState.running q := by
  intro i hi
  obtain ⟨q, left', h', heq⟩ := addCOnes_running_aux c i 0 (by omega) left h
  exact ⟨q, by rw [heq]⟩

/-- **`seedC c` full run.** From the phase-3b1 layout `⟨L · M_d, M_d, gap · M_e⟩`
    (head on the delim `M_d`, the gap holding `gapPat (m+1)` = `m+1` ones), seed
    the counter by `c`: step past the delim, walk to `M_e`, and write `c` ones +
    a fresh `M_e`. Net: `c` ones prepended to the (reversed) gap, head on `M_e`. -/
theorem seedC_run (c : Nat) (L : List Symbol) (m : Nat) :
    ∃ N, steps (seedC c)
        ⟨MachineState.running (seedC c).start,
          ⟨L ++ [Symbol.mark], Symbol.mark, gapPat (m + 1) ++ [Symbol.mark]⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨List.replicate c Symbol.one ++ (gapPat (m + 1)).reverse ++ Symbol.mark :: (L ++ [Symbol.mark]),
            Symbol.mark, []⟩⟩
    ∧ (∀ i < N, ∃ q, (steps (seedC c)
        ⟨MachineState.running (seedC c).start,
          ⟨L ++ [Symbol.mark], Symbol.mark, gapPat (m + 1) ++ [Symbol.mark]⟩⟩ i).state
        = MachineState.running q) := by
  obtain ⟨tl, hgap, htlmf⟩ := gapPat_succ_blank_head m
  rw [hgap]
  have hMRstep : step moveRightOnce
      ⟨MachineState.running moveRightOnce.start,
        ⟨L ++ [Symbol.mark], Symbol.mark, (Symbol.blank :: tl) ++ [Symbol.mark]⟩⟩
      = ⟨MachineState.halted HaltState.accept,
          ⟨Symbol.mark :: (L ++ [Symbol.mark]), Symbol.blank, tl ++ [Symbol.mark]⟩⟩ :=
    (step_moveRightOnce _).trans
      (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by simp [Tape.moveRight]))
  have hWRM := run_of_parts walkRightToMark
    (⟨MachineState.running ⟨0, by omega⟩,
      ⟨Symbol.mark :: (L ++ [Symbol.mark]), Symbol.blank, tl ++ [Symbol.mark]⟩⟩ : Config 1)
    (tl.length + 2)
    (⟨tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
    (walkRightToMark_acceptsAt tl (Symbol.mark :: (L ++ [Symbol.mark])) Symbol.blank [] (by decide) htlmf)
    (walkRightToMark_tape_at tl (Symbol.mark :: (L ++ [Symbol.mark])) Symbol.blank [] (by decide) htlmf)
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToMark_running_at i (Symbol.mark :: (L ++ [Symbol.mark]))
        tl Symbol.blank [] (by decide) htlmf (by omega)⟩)
  have hNav := seq_run_compose moveRightOnce walkRightToMark
    (⟨L ++ [Symbol.mark], Symbol.mark, (Symbol.blank :: tl) ++ [Symbol.mark]⟩ : Tape)
    (⟨Symbol.mark :: (L ++ [Symbol.mark]), Symbol.blank, tl ++ [Symbol.mark]⟩ : Tape)
    (⟨tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
    (run_of_step moveRightOnce _ _ hMRstep)
    hWRM
  have hAdd := run_of_parts (addCOnes c)
    (⟨MachineState.running ⟨0, by omega⟩,
      ⟨tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark]), Symbol.mark, []⟩⟩ : Config (c + 1))
    (c + 1)
    (⟨List.replicate c Symbol.one ++ (tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark])),
        Symbol.mark, []⟩ : Tape)
    (addCOnes_acceptsAt c _ _)
    (addCOnes_tape c _ _)
    (addCOnes_running c _ _)
  have hSeed := seq_run_compose (seq moveRightOnce walkRightToMark) (addCOnes c)
    (⟨L ++ [Symbol.mark], Symbol.mark, (Symbol.blank :: tl) ++ [Symbol.mark]⟩ : Tape)
    (⟨tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark]), Symbol.mark, []⟩ : Tape)
    (⟨List.replicate c Symbol.one ++ (tl.reverse ++ Symbol.blank :: Symbol.mark :: (L ++ [Symbol.mark])),
        Symbol.mark, []⟩ : Tape)
    hNav hAdd
  obtain ⟨P, hPhalt, hPrun⟩ := hSeed
  refine ⟨P, ?_, ?_⟩
  · refine hPhalt.trans ?_
    simp [List.reverse_cons, List.append_assoc]
  · exact hPrun

-- ============================================================================
-- Section 71: rtPrepend prerequisites (prependKZeros 1 run-form)
-- ============================================================================

/-- **`prependKZeros 1` full run** (the round-trip-prepend's writer step). From
    `⟨L, h, R⟩` it preserves `h`, moves left, writes one `zero`, and halts:
    result `⟨L.tail, zero, h :: R⟩` (a fresh `zero` to the immediate left of the
    original head, head on it; if `L = []` the new zero is on the implicit
    blank). Running throughout. -/
theorem prependKZeros_one_run (L : List Symbol) (h : Symbol) (R : List Symbol) :
    ∃ N, steps (prependKZeros 1)
        ⟨MachineState.running (prependKZeros 1).start, ⟨L, h, R⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨L.tail, Symbol.zero, h :: R⟩⟩
    ∧ (∀ i < N, ∃ q, (steps (prependKZeros 1)
        ⟨MachineState.running (prependKZeros 1).start, ⟨L, h, R⟩⟩ i).state
        = MachineState.running q) := by
  refine ⟨2, ?_, ?_⟩
  · show step (prependKZeros 1)
        (step (prependKZeros 1) ⟨MachineState.running ⟨0, Nat.zero_lt_succ 1⟩, ⟨L, h, R⟩⟩) = _
    rw [step_prependKZeros_init 1 (by omega) ⟨L, h, R⟩,
        step_prependKZeros_halt 1 (by omega) ((⟨L, h, R⟩ : Tape).moveLeft)]
    congr 1
    cases L with
    | nil => rfl
    | cons l ls => rfl
  · intro i hi
    rcases i with _ | _ | i'
    · exact ⟨_, rfl⟩
    · exact ⟨⟨1, by omega⟩, by
        show (step (prependKZeros 1)
            ⟨MachineState.running ⟨0, Nat.zero_lt_succ 1⟩, ⟨L, h, R⟩⟩).state = _
        rw [step_prependKZeros_init 1 (by omega) ⟨L, h, R⟩]⟩
    · omega

/-- Forward invariant for the advance phase of `prependKZeros K` (K ≥ 1):
    after `m+1` steps (with `m+1 ≤ K`) the machine is at state `m+1`, has
    dropped `m+1` cells from the left, head on the next cell, with `m` fresh
    zeros plus the preserved original head `h` pushed into `right`. -/
theorem prependKZeros_advance_state (K : Nat) (h_K : 0 < K) :
    ∀ (m : Nat) (_h_le : m + 1 ≤ K) (L : List Symbol) (h : Symbol) (R : List Symbol),
      steps (prependKZeros K)
          ⟨MachineState.running ⟨0, Nat.zero_lt_succ K⟩, ⟨L, h, R⟩⟩ (m + 1)
        = ⟨MachineState.running ⟨m + 1, by omega⟩,
            ⟨L.drop (m + 1), (L.drop m).headD Symbol.blank,
              List.replicate m Symbol.zero ++ h :: R⟩⟩ := by
  intro m
  induction m with
  | zero =>
      intro _h_le L h R
      show step (prependKZeros K) ⟨MachineState.running ⟨0, Nat.zero_lt_succ K⟩, ⟨L, h, R⟩⟩ = _
      rw [step_prependKZeros_init K h_K ⟨L, h, R⟩]
      cases L with
      | nil => rfl
      | cons a rest => rfl
  | succ m ih =>
      intro h_le L h R
      have h_le' : m + 1 ≤ K := by omega
      have h_lt : m + 1 < K := by omega
      show step (prependKZeros K) (steps (prependKZeros K) _ (m + 1)) = _
      rw [ih h_le' L h R]
      rw [step_prependKZeros_advance K (m + 1) (by omega) h_lt
            ⟨L.drop (m + 1), (L.drop m).headD Symbol.blank,
              List.replicate m Symbol.zero ++ h :: R⟩]
      show (⟨MachineState.running ⟨m + 1 + 1, by omega⟩, _⟩ : Config (K+1)) = _
      congr 1
      show ((Tape.mk (L.drop (m+1)) ((L.drop m).headD Symbol.blank)
              (List.replicate m Symbol.zero ++ h :: R)).write Symbol.zero).moveLeft = _
      unfold Tape.write
      simp only
      rw [show L.drop (m + 1 + 1) = (L.drop (m+1)).tail from by rw [List.tail_drop]]
      cases hd : L.drop (m + 1) with
      | nil =>
          show (Tape.moveLeft ⟨[], Symbol.zero, List.replicate m Symbol.zero ++ h :: R⟩) = _
          unfold Tape.moveLeft
          simp only [List.tail_nil, List.headD_nil, List.replicate_succ, List.cons_append]
      | cons a rest =>
          show (Tape.moveLeft ⟨a :: rest, Symbol.zero, List.replicate m Symbol.zero ++ h :: R⟩) = _
          unfold Tape.moveLeft
          simp only [List.tail_cons, List.headD_cons, List.replicate_succ]
          rfl

/-- **General `prependKZeros K` run** (K ≥ 1). From `⟨L, h, R⟩`, preserves the
    head `h`, then writes `K` fresh zeros while moving left, halting on the
    leftmost new zero. Net: `K` zeros to the immediate left of the original
    head, head on the leftmost; `L` loses its first `K` cells. Running
    throughout. Generalizes `prependKZeros_one_run` (the `K = 1` case). -/
theorem prependKZeros_run (K : Nat) (h_K : 0 < K) (L : List Symbol) (h : Symbol) (R : List Symbol) :
    ∃ N, steps (prependKZeros K)
        ⟨MachineState.running (prependKZeros K).start, ⟨L, h, R⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨L.drop K, Symbol.zero, List.replicate (K - 1) Symbol.zero ++ h :: R⟩⟩
    ∧ (∀ i < N, ∃ q, (steps (prependKZeros K)
        ⟨MachineState.running (prependKZeros K).start, ⟨L, h, R⟩⟩ i).state
        = MachineState.running q) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hfull : steps (prependKZeros (K' + 1))
        ⟨MachineState.running (prependKZeros (K' + 1)).start, ⟨L, h, R⟩⟩ ((K' + 1) + 1)
      = ⟨MachineState.halted HaltState.accept,
          ⟨L.drop (K' + 1), Symbol.zero, List.replicate K' Symbol.zero ++ h :: R⟩⟩ := by
    show step (prependKZeros (K' + 1))
        (steps (prependKZeros (K' + 1))
          ⟨MachineState.running ⟨0, Nat.zero_lt_succ (K' + 1)⟩, ⟨L, h, R⟩⟩ (K' + 1)) = _
    rw [prependKZeros_advance_state (K' + 1) (by omega) K' (by omega) L h R]
    rw [step_prependKZeros_halt (K' + 1) (by omega)
          ⟨L.drop (K' + 1), (L.drop K').headD Symbol.blank,
            List.replicate K' Symbol.zero ++ h :: R⟩]
    rfl
  refine run_of_parts (prependKZeros (K' + 1))
    ⟨MachineState.running (prependKZeros (K' + 1)).start, ⟨L, h, R⟩⟩
    ((K' + 1) + 1)
    ⟨L.drop (K' + 1), Symbol.zero, List.replicate K' Symbol.zero ++ h :: R⟩
    ?_ ?_ ?_
  · rw [hfull]
  · rw [hfull]
  · intro i hi
    rcases i with _ | m
    · exact ⟨_, rfl⟩
    · exact ⟨⟨m + 1, by omega⟩, by
        show (steps (prependKZeros (K' + 1))
          ⟨MachineState.running ⟨0, Nat.zero_lt_succ (K' + 1)⟩, ⟨L, h, R⟩⟩ (m + 1)).state = _
        rw [prependKZeros_advance_state (K' + 1) (by omega) m (by omega) L h R]⟩

/-- `walkLeftToMark` run-form: walk left over the mark-free `pre` to the `mark`. -/
theorem walkLeftToMark_run (pre right : List Symbol) (h : Symbol) (rest : List Symbol)
    (h_h : h ≠ Symbol.mark) (h_pre : ∀ s ∈ pre, s ≠ Symbol.mark) :
    ∃ N, steps walkLeftToMark
        ⟨MachineState.running walkLeftToMark.start, ⟨pre ++ Symbol.mark :: rest, h, right⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨rest, Symbol.mark, pre.reverse ++ h :: right⟩⟩
    ∧ (∀ i < N, ∃ q, (steps walkLeftToMark
        ⟨MachineState.running walkLeftToMark.start, ⟨pre ++ Symbol.mark :: rest, h, right⟩⟩ i).state
        = MachineState.running q) :=
  run_of_parts walkLeftToMark
    ⟨MachineState.running ⟨0, by omega⟩, ⟨pre ++ Symbol.mark :: rest, h, right⟩⟩
    (pre.length + 2) ⟨rest, Symbol.mark, pre.reverse ++ h :: right⟩
    (walkLeftToMark_acceptsAt pre right h rest h_h h_pre)
    (walkLeftToMark_tape_at pre right h rest h_h h_pre)
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToMark_running_at i right pre h rest h_h h_pre (by omega)⟩)

/-- `walkRightToMark` run-form: walk right over the mark-free `pre` to the `mark`. -/
theorem walkRightToMark_run (left pre : List Symbol) (h : Symbol) (rest : List Symbol)
    (h_h : h ≠ Symbol.mark) (h_pre : ∀ s ∈ pre, s ≠ Symbol.mark) :
    ∃ N, steps walkRightToMark
        ⟨MachineState.running walkRightToMark.start, ⟨left, h, pre ++ Symbol.mark :: rest⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨pre.reverse ++ h :: left, Symbol.mark, rest⟩⟩
    ∧ (∀ i < N, ∃ q, (steps walkRightToMark
        ⟨MachineState.running walkRightToMark.start, ⟨left, h, pre ++ Symbol.mark :: rest⟩⟩ i).state
        = MachineState.running q) :=
  run_of_parts walkRightToMark
    ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ Symbol.mark :: rest⟩⟩
    (pre.length + 2) ⟨pre.reverse ++ h :: left, Symbol.mark, rest⟩
    (walkRightToMark_acceptsAt pre left h rest h_h h_pre)
    (walkRightToMark_tape_at pre left h rest h_h h_pre)
    (fun i hi => ⟨⟨0, by omega⟩, walkRightToMark_running_at i left pre h rest h_h h_pre (by omega)⟩)

/-- `walkLeftToBlank` run-form: walk left over the nonblank `left` to the implicit
    blank past its end. -/
theorem walkLeftToBlank_run (left right : List Symbol) (h : Symbol)
    (h_h : h ≠ Symbol.blank) (h_left : ∀ s ∈ left, s ≠ Symbol.blank) :
    ∃ N, steps walkLeftToBlank
        ⟨MachineState.running walkLeftToBlank.start, ⟨left, h, right⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨[], Symbol.blank, left.reverse ++ [h] ++ right⟩⟩
    ∧ (∀ i < N, ∃ q, (steps walkLeftToBlank
        ⟨MachineState.running walkLeftToBlank.start, ⟨left, h, right⟩⟩ i).state
        = MachineState.running q) :=
  run_of_parts walkLeftToBlank
    ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, right⟩⟩
    (left.length + 2) ⟨[], Symbol.blank, left.reverse ++ [h] ++ right⟩
    (walkLeftToBlank_acceptsAt left h_h h_left)
    (walkLeftToBlank_tape_at left h_h h_left)
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToBlank_running_at i left right h h_h h_left (by omega)⟩)

/-- **`rtPrepend` full run.** From the head on a just-flipped counter unit
    (`zero`), navigate far-left across `M_d`, `x` (stored reversed as `xrev`),
    `M_s`, and the `z` prepended zeros; prepend ONE more zero; return to `M_d`.
    Net: zeros region `z → z+1`, head ends on `M_d`, everything else intact.
    `cb` = counter cells left of head (L-to-R); `ca` = cells right; `xrev`
    nonempty & mark-free (= `x` reversed). -/
theorem rtPrepend_run (cb ca xrev : List Symbol) (z : Nat)
    (h_xrev_ne : xrev ≠ []) (h_xrev_mf : ∀ s ∈ xrev, s ≠ Symbol.mark)
    (h_cb_mf : ∀ s ∈ cb, s ≠ Symbol.mark) :
    ∃ N, steps rtPrepend
        ⟨MachineState.running rtPrepend.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.zero, ca⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero, Symbol.mark,
            cb ++ Symbol.zero :: ca⟩⟩
    ∧ (∀ i < N, ∃ q, (steps rtPrepend
        ⟨MachineState.running rtPrepend.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.zero, ca⟩⟩ i).state = MachineState.running q) := by
  obtain ⟨xrh, xrt, hxr⟩ : ∃ a b, xrev = a :: b := by
    cases xrev with | nil => exact absurd rfl h_xrev_ne | cons a b => exact ⟨a, b, rfl⟩
  obtain ⟨xh, xt, hxf⟩ : ∃ a b, xrev.reverse = a :: b := by
    cases h : xrev.reverse with
    | nil => exact absurd (by rw [← List.reverse_reverse xrev, h]; rfl) h_xrev_ne
    | cons a b => exact ⟨a, b, rfl⟩
  have bridge_C : xrev.reverse = xrt.reverse ++ [xrh] := by rw [hxr, List.reverse_cons]
  have bridge_I : xrev = xt.reverse ++ [xh] := by
    rw [← List.reverse_reverse xrev, hxf, List.reverse_cons]
  have hxrh_nm : xrh ≠ Symbol.mark := h_xrev_mf xrh (by rw [hxr]; simp)
  have hxrt_mf : ∀ s ∈ xrt, s ≠ Symbol.mark :=
    fun s hs => h_xrev_mf s (by rw [hxr]; exact List.mem_cons_of_mem xrh hs)
  have hxh_nm : xh ≠ Symbol.mark :=
    h_xrev_mf xh ((List.mem_reverse).mp (by rw [hxf]; simp))
  have hxt_mf : ∀ s ∈ xt, s ≠ Symbol.mark :=
    fun s hs => h_xrev_mf s ((List.mem_reverse).mp (by rw [hxf]; exact List.mem_cons_of_mem xh hs))
  have hcbr_mf : ∀ s ∈ cb.reverse, s ≠ Symbol.mark :=
    fun s hs => h_cb_mf s ((List.mem_reverse).mp hs)
  have hZ_mf : ∀ s ∈ List.replicate z Symbol.zero, s ≠ Symbol.mark :=
    fun s hs => by rw [List.eq_of_mem_replicate hs]; decide
  have hZ_nb : ∀ s ∈ List.replicate z Symbol.zero, s ≠ Symbol.blank :=
    fun s hs => by rw [List.eq_of_mem_replicate hs]; decide
  -- the post-D right list, and its cons form for moveRight
  obtain ⟨w, ws, hW⟩ : ∃ w ws, List.replicate z Symbol.zero ++ Symbol.mark ::
      (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)) = w :: ws := by
    cases z with
    | zero => exact ⟨_, _, rfl⟩
    | succ k => exact ⟨_, _, rfl⟩
  -- ===== Leaf runs (bridged to the clean intermediate tapes) =====
  -- A: walkLeftToMark over cb.reverse → M_d (t0 → t1)
  have hA : ∃ N, steps walkLeftToMark
      ⟨MachineState.running walkLeftToMark.start,
        ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
          Symbol.zero, ca⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨xrev ++ Symbol.mark :: List.replicate z Symbol.zero, Symbol.mark, cb ++ Symbol.zero :: ca⟩⟩
      ∧ (∀ i < N, ∃ q, (steps walkLeftToMark ⟨MachineState.running walkLeftToMark.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.zero, ca⟩⟩ i).state = MachineState.running q) := by
    have h := walkLeftToMark_run cb.reverse ca Symbol.zero
      (xrev ++ Symbol.mark :: List.replicate z Symbol.zero) (by decide) hcbr_mf
    rwa [List.reverse_reverse] at h
  -- B: moveLeftOnce off M_d onto rightmost x (t1 → t2)
  have hB := run_of_step moveLeftOnce
      (⟨xrev ++ Symbol.mark :: List.replicate z Symbol.zero, Symbol.mark, cb ++ Symbol.zero :: ca⟩ : Tape)
      (⟨xrt ++ Symbol.mark :: List.replicate z Symbol.zero, xrh,
        Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩ : Tape)
      ((step_moveLeftOnce _).trans (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hxr]; simp [Tape.moveLeft])))
  -- C: walkLeftToMark over xrt → M_s (t2 → t3)
  have hC : ∃ N, steps walkLeftToMark
      ⟨MachineState.running walkLeftToMark.start,
        ⟨xrt ++ Symbol.mark :: List.replicate z Symbol.zero, xrh,
          Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨List.replicate z Symbol.zero, Symbol.mark,
            xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩⟩
      ∧ (∀ i < N, ∃ q, (steps walkLeftToMark ⟨MachineState.running walkLeftToMark.start,
          ⟨xrt ++ Symbol.mark :: List.replicate z Symbol.zero, xrh,
            Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩⟩ i).state = MachineState.running q) := by
    have h := walkLeftToMark_run xrt (Symbol.mark :: (cb ++ Symbol.zero :: ca)) xrh
      (List.replicate z Symbol.zero) hxrh_nm hxrt_mf
    rw [show xrt.reverse ++ xrh :: (Symbol.mark :: (cb ++ Symbol.zero :: ca))
          = xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca) from by
        rw [bridge_C]; simp [List.append_assoc]] at h
    exact h
  -- D: walkLeftToBlank over the zeros → implicit blank (t3 → t4)
  have hD : ∃ N, steps walkLeftToBlank
      ⟨MachineState.running walkLeftToBlank.start,
        ⟨List.replicate z Symbol.zero, Symbol.mark,
          xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨[], Symbol.blank, List.replicate z Symbol.zero ++ Symbol.mark ::
            (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))⟩⟩
      ∧ (∀ i < N, ∃ q, (steps walkLeftToBlank ⟨MachineState.running walkLeftToBlank.start,
          ⟨List.replicate z Symbol.zero, Symbol.mark,
            xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩⟩ i).state
          = MachineState.running q) := by
    have h := walkLeftToBlank_run (List.replicate z Symbol.zero)
      (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)) Symbol.mark (by decide) hZ_nb
    rw [show (List.replicate z Symbol.zero).reverse ++ [Symbol.mark] ++
          (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))
          = List.replicate z Symbol.zero ++ Symbol.mark ::
            (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)) from by
        rw [List.reverse_replicate]; simp [List.append_assoc]] at h
    exact h
  -- E: moveRightOnce (t4 → t5)
  have hE := run_of_step moveRightOnce
      (⟨[], Symbol.blank, List.replicate z Symbol.zero ++ Symbol.mark ::
        (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))⟩ : Tape)
      (⟨[Symbol.blank], w, ws⟩ : Tape)
      ((step_moveRightOnce _).trans (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hW]; simp [Tape.moveRight])))
  -- F: prependKZeros 1 writes the new zero (t5 → t6)
  have hF : ∃ N, steps (prependKZeros 1)
      ⟨MachineState.running (prependKZeros 1).start, ⟨[Symbol.blank], w, ws⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨[], Symbol.zero, List.replicate z Symbol.zero ++ Symbol.mark ::
            (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))⟩⟩
      ∧ (∀ i < N, ∃ q, (steps (prependKZeros 1)
          ⟨MachineState.running (prependKZeros 1).start, ⟨[Symbol.blank], w, ws⟩⟩ i).state
          = MachineState.running q) := by
    have h := prependKZeros_one_run [Symbol.blank] w ws
    rw [show ([Symbol.blank] : List Symbol).tail = [] from rfl, ← hW] at h
    exact h
  -- G: walkRightToMark over the zeros → M_s (t6 → t7)
  have hG : ∃ N, steps walkRightToMark
      ⟨MachineState.running walkRightToMark.start,
        ⟨[], Symbol.zero, List.replicate z Symbol.zero ++ Symbol.mark ::
          (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨List.replicate (z + 1) Symbol.zero, Symbol.mark,
            xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩⟩
      ∧ (∀ i < N, ∃ q, (steps walkRightToMark ⟨MachineState.running walkRightToMark.start,
          ⟨[], Symbol.zero, List.replicate z Symbol.zero ++ Symbol.mark ::
            (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca))⟩⟩ i).state
          = MachineState.running q) := by
    have h := walkRightToMark_run [] (List.replicate z Symbol.zero) Symbol.zero
      (xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)) (by decide) hZ_mf
    rw [show (List.replicate z Symbol.zero).reverse ++ Symbol.zero :: ([] : List Symbol)
          = List.replicate (z + 1) Symbol.zero from by
        rw [List.reverse_replicate]; simp [List.replicate_succ']] at h
    exact h
  -- H: moveRightOnce off M_s onto leftmost x (t7 → t8)
  have hH := run_of_step moveRightOnce
      (⟨List.replicate (z + 1) Symbol.zero, Symbol.mark,
        xrev.reverse ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩ : Tape)
      (⟨Symbol.mark :: List.replicate (z + 1) Symbol.zero, xh,
        xt ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩ : Tape)
      ((step_moveRightOnce _).trans (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hxf]; simp [Tape.moveRight])))
  -- I: walkRightToMark over xt → M_d (t8 → t9)
  have hI : ∃ N, steps walkRightToMark
      ⟨MachineState.running walkRightToMark.start,
        ⟨Symbol.mark :: List.replicate (z + 1) Symbol.zero, xh,
          xt ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero, Symbol.mark,
            cb ++ Symbol.zero :: ca⟩⟩
      ∧ (∀ i < N, ∃ q, (steps walkRightToMark ⟨MachineState.running walkRightToMark.start,
          ⟨Symbol.mark :: List.replicate (z + 1) Symbol.zero, xh,
            xt ++ Symbol.mark :: (cb ++ Symbol.zero :: ca)⟩⟩ i).state = MachineState.running q) := by
    have h := walkRightToMark_run (Symbol.mark :: List.replicate (z + 1) Symbol.zero) xt xh
      (cb ++ Symbol.zero :: ca) hxh_nm hxt_mf
    rw [show xt.reverse ++ xh :: (Symbol.mark :: List.replicate (z + 1) Symbol.zero)
          = xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero from by
        rw [bridge_I]; simp [List.append_assoc]] at h
    exact h
  -- ===== Fold via seq_run_compose (innermost HI → ABCDEFGHI) =====
  have rHI := seq_run_compose moveRightOnce walkRightToMark _ _ _ hH hI
  have rGHI := seq_run_compose walkRightToMark (seq moveRightOnce walkRightToMark) _ _ _ hG rHI
  have rFGHI := seq_run_compose (prependKZeros 1)
    (seq walkRightToMark (seq moveRightOnce walkRightToMark)) _ _ _ hF rGHI
  have rEFGHI := seq_run_compose moveRightOnce
    (seq (prependKZeros 1) (seq walkRightToMark (seq moveRightOnce walkRightToMark))) _ _ _ hE rFGHI
  have rDEFGHI := seq_run_compose walkLeftToBlank
    (seq moveRightOnce (seq (prependKZeros 1) (seq walkRightToMark (seq moveRightOnce walkRightToMark))))
    _ _ _ hD rEFGHI
  have rCDEFGHI := seq_run_compose walkLeftToMark
    (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 1)
      (seq walkRightToMark (seq moveRightOnce walkRightToMark))))) _ _ _ hC rDEFGHI
  have rBCDEFGHI := seq_run_compose moveLeftOnce
    (seq walkLeftToMark (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 1)
      (seq walkRightToMark (seq moveRightOnce walkRightToMark)))))) _ _ _ hB rCDEFGHI
  have rABCDEFGHI := seq_run_compose walkLeftToMark
    (seq moveLeftOnce (seq walkLeftToMark (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 1)
      (seq walkRightToMark (seq moveRightOnce walkRightToMark))))))) _ _ _ hA rBCDEFGHI
  unfold rtPrepend
  exact rABCDEFGHI

/-- `walkRightToOne` run-form: cross blank/zero cells `pre` to the first
    `stop ∈ {one, mark}`. -/
theorem walkRightToOne_run (pre left : List Symbol) (h stop : Symbol) (rest : List Symbol)
    (h_h : h = Symbol.blank ∨ h = Symbol.zero)
    (h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero)
    (h_stop : stop = Symbol.one ∨ stop = Symbol.mark) :
    ∃ N, steps walkRightToOne
        ⟨MachineState.running walkRightToOne.start, ⟨left, h, pre ++ stop :: rest⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨pre.reverse ++ h :: left, stop, rest⟩⟩
    ∧ (∀ i < N, ∃ q, (steps walkRightToOne
        ⟨MachineState.running walkRightToOne.start, ⟨left, h, pre ++ stop :: rest⟩⟩ i).state
        = MachineState.running q) :=
  run_of_parts walkRightToOne
    ⟨MachineState.running ⟨0, by omega⟩, ⟨left, h, pre ++ stop :: rest⟩⟩
    (pre.length + 2) ⟨pre.reverse ++ h :: left, stop, rest⟩
    (walkRightToOne_acceptsAt pre left h stop rest h_h h_pre h_stop)
    (walkRightToOne_tape_at pre left h stop rest h_h h_pre h_stop)
    (fun i hi => ⟨⟨0, by omega⟩,
      walkRightToOne_running_at i left pre h stop rest h_h h_pre h_stop (by omega)⟩)

/-- **`scanFromMark` run.** From head on a `mark` (M_d), `moveRightOnce` then
    `walkRightToOne` scan right over the blank/zero `pre` to the first
    `stop ∈ {one, mark}`, landing on it with `M_d` now in `left`. -/
theorem scanFromMark_run (L pre rest : List Symbol) (stop : Symbol)
    (h_pre : ∀ s ∈ pre, s = Symbol.blank ∨ s = Symbol.zero)
    (h_stop : stop = Symbol.one ∨ stop = Symbol.mark) :
    ∃ N, steps (seq moveRightOnce walkRightToOne)
        ⟨MachineState.running (seq moveRightOnce walkRightToOne).start,
          ⟨L, Symbol.mark, pre ++ stop :: rest⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨pre.reverse ++ Symbol.mark :: L, stop, rest⟩⟩
    ∧ (∀ i < N, ∃ q, (steps (seq moveRightOnce walkRightToOne)
        ⟨MachineState.running (seq moveRightOnce walkRightToOne).start,
          ⟨L, Symbol.mark, pre ++ stop :: rest⟩⟩ i).state = MachineState.running q) := by
  cases pre with
  | nil =>
      exact seq_run_compose moveRightOnce walkRightToOne
        (⟨L, Symbol.mark, [] ++ stop :: rest⟩ : Tape)
        (⟨Symbol.mark :: L, stop, rest⟩ : Tape)
        (⟨([] : List Symbol).reverse ++ Symbol.mark :: L, stop, rest⟩ : Tape)
        (run_of_step moveRightOnce _ _
          ((step_moveRightOnce _).trans (congrArg
            (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) (by simp [Tape.moveRight]))))
        (run_of_step walkRightToOne _ _
          (step_walkRightToOne_stop ⟨Symbol.mark :: L, stop, rest⟩ h_stop))
  | cons p ps =>
      have hp : p = Symbol.blank ∨ p = Symbol.zero := h_pre p (by simp)
      have hps : ∀ s ∈ ps, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => h_pre s (by simp [hs])
      have hcompose := seq_run_compose moveRightOnce walkRightToOne
        (⟨L, Symbol.mark, (p :: ps) ++ stop :: rest⟩ : Tape)
        (⟨Symbol.mark :: L, p, ps ++ stop :: rest⟩ : Tape)
        (⟨ps.reverse ++ p :: (Symbol.mark :: L), stop, rest⟩ : Tape)
        (run_of_step moveRightOnce _ _
          ((step_moveRightOnce _).trans (congrArg
            (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) (by simp [Tape.moveRight]))))
        (walkRightToOne_run ps (Symbol.mark :: L) p stop rest hp hps h_stop)
      rw [show ps.reverse ++ p :: (Symbol.mark :: L) = (p :: ps).reverse ++ Symbol.mark :: L from by
        rw [List.reverse_cons]; simp [List.append_assoc]] at hcompose
      exact hcompose

/-- **`innerBody` one iteration.** Head on the current unit (`hd`, overwritten):
    flip to `zero`, prepend one zero far-left (`rtPrepend`), re-scan from `M_d`
    over `cb ++ zero :: gap` (all blank/zero) to the next `stop ∈ {one, mark}`.
    Net: current → zero, +1 prepended zero, head on `stop`. -/
theorem innerBody_run (cb gap rest : List Symbol) (stop hd : Symbol) (xrev : List Symbol) (z : Nat)
    (h_cb : ∀ s ∈ cb, s = Symbol.blank ∨ s = Symbol.zero)
    (h_gap : ∀ s ∈ gap, s = Symbol.blank ∨ s = Symbol.zero)
    (h_stop : stop = Symbol.one ∨ stop = Symbol.mark)
    (h_xrev_ne : xrev ≠ []) (h_xrev_mf : ∀ s ∈ xrev, s ≠ Symbol.mark) :
    ∃ N, steps innerBody
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero), hd,
            gap ++ stop :: rest⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨(cb ++ Symbol.zero :: gap).reverse ++ Symbol.mark ::
            (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), stop, rest⟩⟩
    ∧ (∀ i < N, ∃ q, (steps innerBody
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero), hd,
            gap ++ stop :: rest⟩⟩ i).state = MachineState.running q) := by
  have h_cb_mf : ∀ s ∈ cb, s ≠ Symbol.mark :=
    fun s hs => by rcases h_cb s hs with h | h <;> rw [h] <;> decide
  have h_pre_zb : ∀ s ∈ cb ++ Symbol.zero :: gap, s = Symbol.blank ∨ s = Symbol.zero := by
    intro s hs; simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with h | rfl | h
    · exact h_cb s h
    · exact Or.inr rfl
    · exact h_gap s h
  have hWrite := run_of_step (writeAndHalt Symbol.zero Direction.stay)
    (⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero), hd,
      gap ++ stop :: rest⟩ : Tape)
    (⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero), Symbol.zero,
      gap ++ stop :: rest⟩ : Tape)
    ((step_writeAndHalt Symbol.zero Direction.stay _).trans (congrArg
      (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1)) (by simp [Tape.write, applyMove])))
  have hRt := rtPrepend_run cb (gap ++ stop :: rest) xrev z h_xrev_ne h_xrev_mf h_cb_mf
  have hScan := scanFromMark_run (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero)
    (cb ++ Symbol.zero :: gap) rest stop h_pre_zb h_stop
  rw [show (cb ++ Symbol.zero :: gap) ++ stop :: rest
        = cb ++ Symbol.zero :: (gap ++ stop :: rest) from by simp [List.append_assoc]] at hScan
  have rRest := seq_run_compose rtPrepend (seq moveRightOnce walkRightToOne) _ _ _ hRt hScan
  have rBody := seq_run_compose (writeAndHalt Symbol.zero Direction.stay)
    (seq rtPrepend (seq moveRightOnce walkRightToOne)) _ _ _ hWrite rRest
  unfold innerBody
  exact rBody

/-- **If `M₁` halt-accepts in one step, `seq M₁ M₂` leaves its start state after
    step 0.** For `i ≥ 1`, the composite's state is in `M₂`'s (lifted-right)
    space, never `running (seq M₁ M₂).start = liftFinLeft m M₁.start`. The
    no-exit enabler for loops whose body is `seq (writeAndHalt …) …`. -/
theorem seq_state_ne_start_after_one {n m : Nat} (M₁ : TM n) (M₂ : TM m) (t : Tape)
    (h_acc : (steps M₁ ⟨MachineState.running M₁.start, t⟩ 1).state
      = MachineState.halted HaltState.accept) (k : Nat) :
    (steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ (k + 1)).state
      ≠ MachineState.running (seq M₁ M₂).start := by
  have hredirect : steps (seq M₁ M₂) ⟨MachineState.running (seq M₁ M₂).start, t⟩ 1
      = ⟨MachineState.running (liftFinRight n M₂.start),
          (steps M₁ ⟨MachineState.running M₁.start, t⟩ 1).tape⟩ :=
    steps_seq_redirect_config M₁ M₂ ⟨MachineState.running M₁.start, t⟩
      (steps M₁ ⟨MachineState.running M₁.start, t⟩ 1).tape 0
      (fun i hi => ⟨M₁.start, by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl⟩)
      h_acc rfl
  rw [show k + 1 = 1 + k from by omega, steps_add, hredirect,
      show (⟨MachineState.running (liftFinRight n M₂.start),
              (steps M₁ ⟨MachineState.running M₁.start, t⟩ 1).tape⟩ : Config (n + m))
          = ⟨liftStateRight n (MachineState.running M₂.start),
              (steps M₁ ⟨MachineState.running M₁.start, t⟩ 1).tape⟩ from rfl,
      steps_seq_right_match M₁ M₂
        ⟨MachineState.running M₂.start, (steps M₁ ⟨MachineState.running M₁.start, t⟩ 1).tape⟩ k]
  cases hs : (steps M₂
      ⟨MachineState.running M₂.start, (steps M₁ ⟨MachineState.running M₁.start, t⟩ 1).tape⟩ k).state with
  | halted h => simp [liftStateRight]
  | running q =>
      simp only [liftStateRight]
      intro hcontra
      have heq : liftFinRight n q = (seq M₁ M₂).start := MachineState.running.inj hcontra
      have hval := congrArg Fin.val heq
      simp only [liftFinRight] at hval
      have hlt := M₁.start.isLt
      simp only [seq, liftFinLeft] at hval
      omega

/-- `innerBody_run` packaged for `loop_with_exit` (head on a `one`): halt at
    `N+1`, running for `i ≤ N`, and never re-hits `innerBody.start` reading
    `mark` (the loop no-exit clause). -/
theorem innerBody_run' (cb gap rest : List Symbol) (stop : Symbol) (xrev : List Symbol) (z : Nat)
    (h_cb : ∀ s ∈ cb, s = Symbol.blank ∨ s = Symbol.zero)
    (h_gap : ∀ s ∈ gap, s = Symbol.blank ∨ s = Symbol.zero)
    (h_stop : stop = Symbol.one ∨ stop = Symbol.mark)
    (h_xrev_ne : xrev ≠ []) (h_xrev_mf : ∀ s ∈ xrev, s ≠ Symbol.mark) :
    ∃ N, steps innerBody
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, gap ++ stop :: rest⟩⟩ (N + 1)
      = ⟨MachineState.halted HaltState.accept,
          ⟨(cb ++ Symbol.zero :: gap).reverse ++ Symbol.mark ::
            (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), stop, rest⟩⟩
    ∧ (∀ i ≤ N, ∃ q, (steps innerBody
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, gap ++ stop :: rest⟩⟩ i).state = MachineState.running q)
    ∧ (∀ i ≤ N, ¬((steps innerBody
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, gap ++ stop :: rest⟩⟩ i).state = MachineState.running innerBody.start
      ∧ (steps innerBody
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, gap ++ stop :: rest⟩⟩ i).tape.read = Symbol.mark)) := by
  obtain ⟨M, hcfg, hrun⟩ := innerBody_run cb gap rest stop Symbol.one xrev z h_cb h_gap h_stop h_xrev_ne h_xrev_mf
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    cases M with
    | zero => rw [steps_zero] at hcfg; exact absurd (congrArg Config.state hcfg) (by simp)
    | succ N => exact ⟨N, rfl⟩
  refine ⟨N, hcfg, fun i hi => hrun i (by omega), ?_⟩
  intro i hi
  rintro ⟨hstate, hread⟩
  cases i with
  | zero => rw [steps_zero] at hread; simp [Tape.read] at hread
  | succ k =>
      exact seq_state_ne_start_after_one (writeAndHalt Symbol.zero Direction.stay)
        (seq rtPrepend (seq moveRightOnce walkRightToOne))
        ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
          Symbol.one, gap ++ stop :: rest⟩
        (congrArg Config.state (step_writeAndHalt Symbol.zero Direction.stay _)) k hstate

/-- Counter cells to the right of the current `one`: `gaps i` = blank/zero cells
    before the `i`-th subsequent one, `fgap` = final gap before `M_e`. -/
def counterTail : List (List Symbol) → List Symbol → List Symbol
  | [], fgap => fgap
  | g :: gs, fgap => g ++ Symbol.one :: counterTail gs fgap

/-- The processed counter prefix (left of `M_d`) after `innerLoop`: each one is
    flipped to `zero`, gaps preserved. -/
def processedCb : List (List Symbol) → List Symbol → List Symbol → List Symbol
  | [], fgap, cb => cb ++ Symbol.zero :: fgap
  | g :: gs, fgap, cb => processedCb gs fgap (cb ++ Symbol.zero :: g)

/-- **`innerLoop` full run.** From head on the leftmost `one` of the counter
    (`gaps.length + 1` ones total, interleaved with blank/zero gaps), the loop
    flips every one to `zero`, prepends `gaps.length + 1` zeros far-left, and
    halts on `M_e`. Running throughout. -/
theorem innerLoop_run : ∀ (gaps : List (List Symbol)) (fgap cb xrev : List Symbol) (z : Nat)
    (Rtail : List Symbol),
    (∀ g ∈ gaps, ∀ s ∈ g, s = Symbol.blank ∨ s = Symbol.zero) →
    (∀ s ∈ fgap, s = Symbol.blank ∨ s = Symbol.zero) →
    (∀ s ∈ cb, s = Symbol.blank ∨ s = Symbol.zero) →
    xrev ≠ [] → (∀ s ∈ xrev, s ≠ Symbol.mark) →
    ∃ M, steps innerLoop
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail gaps fgap ++ Symbol.mark :: Rtail⟩⟩ M
      = ⟨MachineState.halted HaltState.accept,
          ⟨(processedCb gaps fgap cb).reverse ++ Symbol.mark ::
            (xrev ++ Symbol.mark :: List.replicate (z + gaps.length + 1) Symbol.zero),
            Symbol.mark, Rtail⟩⟩
    ∧ (∀ i < M, ∃ q, (steps innerLoop
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail gaps fgap ++ Symbol.mark :: Rtail⟩⟩ i).state
        = MachineState.running q) := by
  intro gaps
  induction gaps with
  | nil =>
      intro fgap cb xrev z Rtail _ h_fgap h_cb h_xrev_ne h_xrev_mf
      obtain ⟨N, hcfg, hrun, hnoexit⟩ :=
        innerBody_run' cb fgap Rtail Symbol.mark xrev z h_cb h_fgap (Or.inr rfl) h_xrev_ne h_xrev_mf
      have hsingle := loop_with_exit_running_single innerBody Symbol.mark
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ N hrun hnoexit (congrArg Config.state hcfg)
      refine ⟨(N + 1) + 1, ?_, ?_⟩
      · unfold innerLoop
        rw [steps_add, loop_with_exit_runs_body_then_loops innerBody Symbol.mark
          ⟨MachineState.running innerBody.start,
            ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩
          N hrun hnoexit (congrArg Config.state hcfg),
          show (steps innerBody
              ⟨MachineState.running innerBody.start,
                ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
                  Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ (N + 1)).tape
              = ⟨(processedCb [] fgap cb).reverse ++ Symbol.mark ::
                  (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩
            from congrArg Config.tape hcfg]
        exact step_loop_with_exit_exit innerBody Symbol.mark _ rfl
      · intro i hi
        exact hsingle i (by omega)
  | cons g gs ih =>
      intro fgap cb xrev z Rtail h_gaps h_fgap h_cb h_xrev_ne h_xrev_mf
      have h_g : ∀ s ∈ g, s = Symbol.blank ∨ s = Symbol.zero := h_gaps g (by simp)
      have h_gs : ∀ g' ∈ gs, ∀ s ∈ g', s = Symbol.blank ∨ s = Symbol.zero :=
        fun g' hg' => h_gaps g' (List.mem_cons_of_mem g hg')
      have h_cb' : ∀ s ∈ cb ++ Symbol.zero :: g, s = Symbol.blank ∨ s = Symbol.zero := by
        intro s hs; simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with h | rfl | h
        · exact h_cb s h
        · exact Or.inr rfl
        · exact h_g s h
      rw [show counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail
            = g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail) from by
          simp [counterTail, List.append_assoc]]
      obtain ⟨N, hcfg, hrun, hnoexit⟩ :=
        innerBody_run' cb g (counterTail gs fgap ++ Symbol.mark :: Rtail) Symbol.one xrev z
          h_cb h_g (Or.inl rfl) h_xrev_ne h_xrev_mf
      obtain ⟨M', hM'halt, hM'run⟩ := ih fgap (cb ++ Symbol.zero :: g) xrev (z + 1) Rtail h_gs h_fgap h_cb' h_xrev_ne h_xrev_mf
      have hsingle := loop_with_exit_running_single innerBody Symbol.mark
        ⟨MachineState.running innerBody.start,
          ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)⟩⟩
        N hrun hnoexit (congrArg Config.state hcfg)
      have h_iter : steps innerLoop
          ⟨MachineState.running innerBody.start,
            ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)⟩⟩ (N + 1)
          = ⟨MachineState.running innerBody.start,
              ⟨(cb ++ Symbol.zero :: g).reverse ++ Symbol.mark ::
                (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero),
                Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩⟩ := by
        unfold innerLoop
        rw [loop_with_exit_runs_body_then_loops innerBody Symbol.mark
          ⟨MachineState.running innerBody.start,
            ⟨cb.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, g ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)⟩⟩
          N hrun hnoexit (congrArg Config.state hcfg)]
        congr 1
        exact congrArg Config.tape hcfg
      refine ⟨(N + 1) + M', ?_, ?_⟩
      · rw [steps_add, h_iter]
        refine hM'halt.trans ?_
        simp only [processedCb]
        rw [show z + (g :: gs).length + 1 = (z + 1) + gs.length + 1 from by
          simp only [List.length_cons]; omega]
      · intro i hi
        rcases Nat.lt_or_ge i (N + 1) with hlt | hge
        · exact hsingle i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
          rw [steps_add, h_iter]
          exact hM'run i' (by omega)

-- ============================================================================
-- Section 73: outerLoop (triangular nested loop) — item 7
-- ============================================================================

/-- A list of all-`blank` cells is fixed by `flipZO`. -/
theorem map_flipZO_blank (l : List Symbol) (h : ∀ s ∈ l, s = Symbol.blank) :
    l.map flipZO = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      have ha : a = Symbol.blank := h a (by simp)
      have has : ∀ s ∈ as, s = Symbol.blank := fun s hs => h s (by simp [hs])
      rw [List.map_cons, ih has, ha]; rfl

/-- The post-`innerLoop` counter from the first unit-`zero` onward (i.e.
    `processedCb` minus its `cb` prefix). -/
def processedTail : List (List Symbol) → List Symbol → List Symbol
  | [], fgap => Symbol.zero :: fgap
  | g :: gs, fgap => Symbol.zero :: g ++ processedTail gs fgap

/-- `processedCb` factors as `cb ++ processedTail` (it only prepends to `cb`). -/
theorem processedCb_eq (gaps : List (List Symbol)) (fgap cb : List Symbol) :
    processedCb gaps fgap cb = cb ++ processedTail gaps fgap := by
  induction gaps generalizing cb with
  | nil => rfl
  | cons g gs ih =>
      show processedCb gs fgap (cb ++ Symbol.zero :: g) = _
      rw [ih (cb ++ Symbol.zero :: g)]; simp [processedTail, List.append_assoc]

/-- `resetDecrement`'s `flipZO` sweep over `processedTail` (all gaps blank)
    turns the unit-zeros back into ones, recovering the next round's
    `counterTail` with the new leftmost `one` exposed at the front. -/
theorem processedTail_map_flipZO (gs : List (List Symbol)) (fgap : List Symbol)
    (h_gs : ∀ g ∈ gs, ∀ s ∈ g, s = Symbol.blank) (h_fgap : ∀ s ∈ fgap, s = Symbol.blank) :
    (processedTail gs fgap).map flipZO = Symbol.one :: counterTail gs fgap := by
  induction gs generalizing fgap with
  | nil =>
      show (Symbol.zero :: fgap).map flipZO = _
      rw [List.map_cons, map_flipZO_blank fgap h_fgap]; rfl
  | cons g gs ih =>
      have h_g : ∀ s ∈ g, s = Symbol.blank := h_gs g (by simp)
      have h_gs' : ∀ g' ∈ gs, ∀ s ∈ g', s = Symbol.blank := fun g' hg' => h_gs g' (by simp [hg'])
      show (Symbol.zero :: g ++ processedTail gs fgap).map flipZO = _
      rw [List.map_append, List.map_cons, map_flipZO_blank g h_g, ih fgap h_gs' h_fgap]
      simp [flipZO, counterTail]

/-- **Nav-prefix combinator.** Given a run-form for `REST` starting at the
    post-nav tape (head on the first counter cell `chead`, M_e back in the
    right), produce a run-form for
    `seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce REST))` starting on
    M_e. This discharges the two `moveLeftOnce;walkLeftToMark;moveRightOnce` nav
    blocks of `outerBody` (whose right-nested `seq` structure forces peeling one
    primitive at a time, so a standalone 3-machine nav lemma won't plug in). -/
theorem nav_prefix_run {k : Nat} (REST : TM k)
    (chead : Symbol) (ctail Lrest Rtail : List Symbol) (tfin : Tape)
    (h_mf : ∀ s ∈ chead :: ctail, s ≠ Symbol.mark)
    (hREST : ∃ N, steps REST
        ⟨MachineState.running REST.start, ⟨Symbol.mark :: Lrest, chead, ctail ++ Symbol.mark :: Rtail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, tfin⟩
      ∧ (∀ i < N, ∃ q, (steps REST
        ⟨MachineState.running REST.start, ⟨Symbol.mark :: Lrest, chead, ctail ++ Symbol.mark :: Rtail⟩⟩ i).state
        = MachineState.running q)) :
    ∃ N, steps (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce REST)))
        ⟨MachineState.running (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce REST))).start,
          ⟨(chead :: ctail).reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, tfin⟩
    ∧ (∀ i < N, ∃ q, (steps (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce REST)))
        ⟨MachineState.running (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce REST))).start,
          ⟨(chead :: ctail).reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩⟩ i).state
        = MachineState.running q) := by
  obtain ⟨cInit, cLast, hC⟩ : ∃ a b, chead :: ctail = a ++ [b] := by
    obtain ⟨l, b, h⟩ := (List.eq_nil_or_concat (chead :: ctail)).resolve_left (by simp)
    exact ⟨l, b, by rw [h, List.concat_eq_append]⟩
  have hcLast_nm : cLast ≠ Symbol.mark := h_mf cLast (by rw [hC]; simp)
  have hcInit_mf : ∀ s ∈ cInit, s ≠ Symbol.mark := fun s hs => h_mf s (by rw [hC]; simp [hs])
  have hCrev : (chead :: ctail).reverse = cLast :: cInit.reverse := by rw [hC, List.reverse_append]; simp
  have hA := run_of_step moveLeftOnce
      (⟨(chead :: ctail).reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩ : Tape)
      (⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩ : Tape)
      ((step_moveLeftOnce _).trans (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hCrev]; simp [Tape.moveLeft])))
  have hB := walkLeftToMark_run cInit.reverse (Symbol.mark :: Rtail) cLast Lrest hcLast_nm
    (fun s hs => hcInit_mf s ((List.mem_reverse).mp hs))
  rw [show (cInit.reverse).reverse ++ cLast :: Symbol.mark :: Rtail
        = (chead :: ctail) ++ Symbol.mark :: Rtail from by rw [List.reverse_reverse, hC]; simp] at hB
  have hMR := run_of_step moveRightOnce
      (⟨Lrest, Symbol.mark, (chead :: ctail) ++ Symbol.mark :: Rtail⟩ : Tape)
      (⟨Symbol.mark :: Lrest, chead, ctail ++ Symbol.mark :: Rtail⟩ : Tape)
      ((step_moveRightOnce _).trans (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by simp [Tape.moveRight])))
  have hMR_REST := seq_run_compose moveRightOnce REST
    (⟨Lrest, Symbol.mark, (chead :: ctail) ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨Symbol.mark :: Lrest, chead, ctail ++ Symbol.mark :: Rtail⟩ : Tape) tfin hMR hREST
  have hB_rest := seq_run_compose walkLeftToMark (seq moveRightOnce REST)
    (⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩ : Tape)
    (⟨Lrest, Symbol.mark, (chead :: ctail) ++ Symbol.mark :: Rtail⟩ : Tape) tfin hB hMR_REST
  exact seq_run_compose moveLeftOnce (seq walkLeftToMark (seq moveRightOnce REST))
    (⟨(chead :: ctail).reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩ : Tape)
    (⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩ : Tape) tfin hA hB_rest

theorem processedTail_bz (gs : List (List Symbol)) (fgap : List Symbol)
    (h_gs : ∀ g ∈ gs, ∀ s ∈ g, s = Symbol.blank) (h_fgap : ∀ s ∈ fgap, s = Symbol.blank) :
    ∀ s ∈ processedTail gs fgap, s = Symbol.blank ∨ s = Symbol.zero := by
  induction gs generalizing fgap with
  | nil =>
      intro s hs
      rcases List.mem_cons.mp hs with h | h
      · exact Or.inr h
      · exact Or.inl (h_fgap s h)
  | cons g gs ih =>
      intro s hs
      have h_g : ∀ s ∈ g, s = Symbol.blank := h_gs g (by simp)
      have h_gs' : ∀ g' ∈ gs, ∀ s ∈ g', s = Symbol.blank := fun g' hg' => h_gs g' (by simp [hg'])
      rw [processedTail] at hs
      simp only [List.mem_append, List.mem_cons] at hs
      rcases hs with (rfl | hg) | hpt
      · exact Or.inr rfl
      · exact Or.inl (h_g s hg)
      · exact ih fgap h_gs' h_fgap s hpt

theorem counterTail_bo (gs : List (List Symbol)) (fgap : List Symbol)
    (h_gs : ∀ g ∈ gs, ∀ s ∈ g, s = Symbol.blank) (h_fgap : ∀ s ∈ fgap, s = Symbol.blank) :
    ∀ s ∈ counterTail gs fgap, s = Symbol.blank ∨ s = Symbol.one := by
  induction gs generalizing fgap with
  | nil => intro s hs; exact Or.inl (h_fgap s hs)
  | cons g gs ih =>
      intro s hs
      have h_g : ∀ s ∈ g, s = Symbol.blank := h_gs g (by simp)
      have h_gs' : ∀ g' ∈ gs, ∀ s ∈ g', s = Symbol.blank := fun g' hg' => h_gs g' (by simp [hg'])
      rw [counterTail] at hs
      simp only [List.mem_append, List.mem_cons] at hs
      rcases hs with hg | rfl | hrest
      · exact Or.inl (h_g s hg)
      · exact Or.inr rfl
      · exact ih fgap h_gs' h_fgap s hrest

theorem outerBody_run_cons (cbt g xrev : List Symbol) (gs : List (List Symbol))
    (fgap : List Symbol) (z : Nat) (Rtail : List Symbol)
    (h_cbt : ∀ s ∈ cbt, s = Symbol.blank) (h_g : ∀ s ∈ g, s = Symbol.blank)
    (h_gs : ∀ g' ∈ gs, ∀ s ∈ g', s = Symbol.blank) (h_fgap : ∀ s ∈ fgap, s = Symbol.blank)
    (h_xrev_ne : xrev ≠ []) (h_xrev_mf : ∀ s ∈ xrev, s ≠ Symbol.mark) :
    ∃ N, steps outerBody
        ⟨MachineState.running outerBody.start,
          ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
            (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
            Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩⟩
    ∧ (∀ i < N, ∃ q, (steps outerBody
        ⟨MachineState.running outerBody.start,
          ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩⟩ i).state
        = MachineState.running q) := by
  have h_cb' : ∀ s ∈ (Symbol.blank :: cbt), s = Symbol.blank ∨ s = Symbol.zero := by
    intro s hs; rcases List.mem_cons.mp hs with h | h
    · exact Or.inl h
    · exact Or.inl (h_cbt s h)
  have h_gaps : ∀ g' ∈ (g :: gs), ∀ s ∈ g', s = Symbol.blank ∨ s = Symbol.zero := by
    intro g' hg' s hs; rcases List.mem_cons.mp hg' with h | h
    · subst h; exact Or.inl (h_g s hs)
    · exact Or.inl (h_gs g' h s hs)
  have h_fgapBZ : ∀ s ∈ fgap, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => Or.inl (h_fgap s hs)
  have hpt_bz := processedTail_bz gs fgap h_gs h_fgap
  -- C2 cons form
  have hC2eq : processedCb (g :: gs) fgap (Symbol.blank :: cbt)
      = Symbol.blank :: (cbt ++ Symbol.zero :: (g ++ processedTail gs fgap)) := by
    rw [processedCb_eq]
    rfl
  -- C2 mark-free
  have h_C2_mf : ∀ s ∈ (Symbol.blank :: (cbt ++ Symbol.zero :: (g ++ processedTail gs fgap))), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]; decide
    · simp only [List.mem_append, List.mem_cons] at h
      rcases h with hc | rfl | hg | hpt
      · rw [h_cbt s hc]; decide
      · decide
      · rw [h_g s hg]; decide
      · rcases hpt_bz s hpt with h' | h' <;> rw [h'] <;> decide
  -- step 1: innerLoop run T0 → T2
  have hInner := innerLoop_run (g :: gs) fgap (Symbol.blank :: cbt) xrev z Rtail
    h_gaps h_fgapBZ h_cb' h_xrev_ne h_xrev_mf
  rw [hC2eq] at hInner
  -- pre for resetDecrement
  have h_pre : ∀ s ∈ (g ++ processedTail gs fgap), s = Symbol.blank ∨ s = Symbol.zero := by
    intro s hs; simp only [List.mem_append] at hs
    rcases hs with hg | hpt
    · exact Or.inl (h_g s hg)
    · exact hpt_bz s hpt
  -- flipZO of pre
  have hmapeq : (g ++ processedTail gs fgap).map flipZO = g ++ Symbol.one :: counterTail gs fgap := by
    rw [List.map_append, map_flipZO_blank g h_g, processedTail_map_flipZO gs fgap h_gs h_fgap]
  -- the BB' = blank :: bbTail decomposition
  obtain ⟨bbTail, hbb_eq, hbb_blank⟩ :
      ∃ t, (cbt ++ Symbol.blank :: Symbol.blank :: g = Symbol.blank :: t) ∧ (∀ s ∈ t, s = Symbol.blank) := by
    cases cbt with
    | nil => exact ⟨Symbol.blank :: g, rfl, by
        intro s hs; rcases List.mem_cons.mp hs with h | h
        · exact h
        · exact h_g s h⟩
    | cons c cs =>
        have hc : c = Symbol.blank := h_cbt c (by simp)
        refine ⟨cs ++ Symbol.blank :: Symbol.blank :: g, by rw [hc]; rfl, ?_⟩
        intro s hs; simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hcs | rfl | rfl | hg
        · exact h_cbt s (by simp [hcs])
        · rfl
        · rfl
        · exact h_g s hg
  -- resetDecrement run
  have hReset := resetDecrement_run_lead cbt (g ++ processedTail gs fgap)
    (Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero))
    Rtail h_cbt h_pre
  rw [hmapeq] at hReset
  -- KEY list fact and the bridge of reset's output to the C3.reverse form
  have hKEY : bbTail.reverse ++ [Symbol.blank]
      = g.reverse ++ Symbol.blank :: Symbol.blank :: cbt.reverse := by
    have h := congrArg List.reverse hbb_eq
    rw [List.reverse_cons] at h
    rw [← h]; simp [List.reverse_append, List.append_assoc]
  have hbridge : (g ++ Symbol.one :: counterTail gs fgap).reverse
        ++ Symbol.blank :: Symbol.blank :: (cbt.reverse
        ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero))
      = (Symbol.blank :: (bbTail ++ Symbol.one :: counterTail gs fgap)).reverse
        ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero) := by
    have e : (Symbol.blank :: (bbTail ++ Symbol.one :: counterTail gs fgap)).reverse
        = (Symbol.one :: counterTail gs fgap).reverse ++ (bbTail.reverse ++ [Symbol.blank]) := by
      simp [List.reverse_cons, List.reverse_append, List.append_assoc]
    rw [e, hKEY]
    simp [List.reverse_append, List.append_assoc]
  rw [hbridge] at hReset
  -- final walkRightToOne: from M_d-right (blank prefix bbTail) cross to the new leftmost one
  have h_bbTail_bz : ∀ s ∈ bbTail, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => Or.inl (hbb_blank s hs)
  have hFinalWRTO := walkRightToOne_run bbTail
    (Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero))
    Symbol.blank Symbol.one (counterTail gs fgap ++ Symbol.mark :: Rtail)
    (Or.inl rfl) h_bbTail_bz (Or.inl rfl)
  -- bridge hFinalWRTO output left to T6's left, and input right grouping
  rw [show bbTail.reverse ++ Symbol.blank :: Symbol.mark
          :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero)
        = (cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark
          :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero) from by
      rw [hbb_eq]; simp [List.reverse_cons, List.append_assoc]] at hFinalWRTO
  rw [show bbTail ++ Symbol.one :: (counterTail gs fgap ++ Symbol.mark :: Rtail)
        = (bbTail ++ Symbol.one :: counterTail gs fgap) ++ Symbol.mark :: Rtail from by
      simp [List.append_assoc]] at hFinalWRTO
  have h_C3_mf : ∀ s ∈ (Symbol.blank :: (bbTail ++ Symbol.one :: counterTail gs fgap)), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]; decide
    · simp only [List.mem_append, List.mem_cons] at h
      rcases h with hb | rfl | hct
      · rw [hbb_blank s hb]; decide
      · decide
      · rcases counterTail_bo gs fgap h_gs h_fgap s hct with h' | h' <;> rw [h'] <;> decide
  have hZ := nav_prefix_run walkRightToOne Symbol.blank (bbTail ++ Symbol.one :: counterTail gs fgap)
    (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero) Rtail
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    h_C3_mf hFinalWRTO
  have hY := seq_run_compose resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne)))
    (⟨Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.blank, (cbt ++ Symbol.zero :: (g ++ processedTail gs fgap)) ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(Symbol.blank :: (bbTail ++ Symbol.one :: counterTail gs fgap)).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    hReset hZ
  have hX := nav_prefix_run (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))
    Symbol.blank (cbt ++ Symbol.zero :: (g ++ processedTail gs fgap))
    (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero) Rtail
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    h_C2_mf hY
  have hInnerX := seq_run_compose innerLoop (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne)))))))
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(Symbol.blank :: (cbt ++ Symbol.zero :: (g ++ processedTail gs fgap))).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    hInner hX
  have hWRTO0 := run_of_step walkRightToOne
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (step_walkRightToOne_stop _ (Or.inl rfl))
  exact seq_run_compose walkRightToOne (seq innerLoop (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))))))
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: g).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
        Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    hWRTO0 hInnerX


theorem outerBody_run_nil (cbt xrev : List Symbol) (fgap : List Symbol) (z : Nat) (Rtail : List Symbol)
    (h_cbt : ∀ s ∈ cbt, s = Symbol.blank) (h_fgap : ∀ s ∈ fgap, s = Symbol.blank)
    (h_xrev_ne : xrev ≠ []) (h_xrev_mf : ∀ s ∈ xrev, s ≠ Symbol.mark) :
    ∃ N, steps outerBody
        ⟨MachineState.running outerBody.start,
          ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
            (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero),
            Symbol.mark, Rtail⟩⟩
    ∧ (∀ i < N, ∃ q, (steps outerBody
        ⟨MachineState.running outerBody.start,
          ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ i).state
        = MachineState.running q) := by
  have h_cb' : ∀ s ∈ (Symbol.blank :: cbt), s = Symbol.blank ∨ s = Symbol.zero := by
    intro s hs; rcases List.mem_cons.mp hs with h | h
    · exact Or.inl h
    · exact Or.inl (h_cbt s h)
  have h_gaps : ∀ g' ∈ ([] : List (List Symbol)), ∀ s ∈ g', s = Symbol.blank ∨ s = Symbol.zero := by
    intro g' hg'; exact absurd hg' (by simp)
  have h_fgapBZ : ∀ s ∈ fgap, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => Or.inl (h_fgap s hs)
  -- C2 cons form: processedCb [] fgap (blank::cbt) = blank :: (cbt ++ zero :: fgap)
  have hC2eq : processedCb [] fgap (Symbol.blank :: cbt)
      = Symbol.blank :: (cbt ++ Symbol.zero :: fgap) := by
    rw [processedCb_eq]; rfl
  have h_C2_mf : ∀ s ∈ (Symbol.blank :: (cbt ++ Symbol.zero :: fgap)), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]; decide
    · simp only [List.mem_append, List.mem_cons] at h
      rcases h with hc | rfl | hf
      · rw [h_cbt s hc]; decide
      · decide
      · rw [h_fgap s hf]; decide
  have hInner := innerLoop_run [] fgap (Symbol.blank :: cbt) xrev z Rtail
    h_gaps h_fgapBZ h_cb' h_xrev_ne h_xrev_mf
  rw [hC2eq] at hInner
  -- reset
  have hReset := resetDecrement_run_lead cbt fgap
    (Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero)) Rtail h_cbt h_fgapBZ
  rw [map_flipZO_blank fgap h_fgap] at hReset
  -- bbTail
  obtain ⟨bbTail, hbb_eq, hbb_blank⟩ :
      ∃ t, (cbt ++ Symbol.blank :: Symbol.blank :: fgap = Symbol.blank :: t) ∧ (∀ s ∈ t, s = Symbol.blank) := by
    cases cbt with
    | nil => exact ⟨Symbol.blank :: fgap, rfl, by
        intro s hs; rcases List.mem_cons.mp hs with h | h
        · exact h
        · exact h_fgap s h⟩
    | cons c cs =>
        have hc : c = Symbol.blank := h_cbt c (by simp)
        refine ⟨cs ++ Symbol.blank :: Symbol.blank :: fgap, by rw [hc]; rfl, ?_⟩
        intro s hs; simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hcs | rfl | rfl | hf
        · exact h_cbt s (by simp [hcs])
        · rfl
        · rfl
        · exact h_fgap s hf
  -- bridge reset output to C3.reverse form
  have hKEY : bbTail.reverse ++ [Symbol.blank]
      = fgap.reverse ++ Symbol.blank :: Symbol.blank :: cbt.reverse := by
    have h := congrArg List.reverse hbb_eq
    rw [List.reverse_cons] at h
    rw [← h]; simp [List.reverse_append, List.append_assoc]
  have hbridge : fgap.reverse
        ++ Symbol.blank :: Symbol.blank :: (cbt.reverse
        ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero))
      = (Symbol.blank :: bbTail).reverse
        ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero) := by
    rw [List.reverse_cons, hKEY]; simp [List.append_assoc]
  rw [hbridge] at hReset
  -- final walkRightToOne crosses the all-blank counter to M_e (stop = mark)
  have h_bbTail_bz : ∀ s ∈ bbTail, s = Symbol.blank ∨ s = Symbol.zero := fun s hs => Or.inl (hbb_blank s hs)
  have hFinalWRTO := walkRightToOne_run bbTail
    (Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero))
    Symbol.blank Symbol.mark Rtail (Or.inl rfl) h_bbTail_bz (Or.inr rfl)
  rw [show bbTail.reverse ++ Symbol.blank :: Symbol.mark
          :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero)
        = (cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark
          :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero) from by
      rw [hbb_eq]; simp [List.reverse_cons, List.append_assoc]] at hFinalWRTO
  have h_C3_mf : ∀ s ∈ (Symbol.blank :: bbTail), s ≠ Symbol.mark := by
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · rw [h]; decide
    · rw [hbb_blank s h]; decide
  have hZ := nav_prefix_run walkRightToOne Symbol.blank bbTail
    (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero) Rtail
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    h_C3_mf hFinalWRTO
  have hY := seq_run_compose resetDecrement
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne)))
    (⟨Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero),
        Symbol.blank, (cbt ++ Symbol.zero :: fgap) ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(Symbol.blank :: bbTail).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    hReset hZ
  have hX := nav_prefix_run (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))
    Symbol.blank (cbt ++ Symbol.zero :: fgap)
    (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero) Rtail
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    h_C2_mf hY
  have hInnerX := seq_run_compose innerLoop
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne)))))))
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(Symbol.blank :: (cbt ++ Symbol.zero :: fgap)).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    hInner hX
  have hWRTO0 := run_of_step walkRightToOne
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (step_walkRightToOne_stop _ (Or.inl rfl))
  exact seq_run_compose walkRightToOne
    (seq innerLoop (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))))))
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
        Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩ : Tape)
    (⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
        (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩ : Tape)
    hWRTO0 hInnerX


/-- Triangular numbers `triNat n = 0 + 1 + … + n` (local; Encoding.tri is private). -/
def triNat : Nat → Nat
  | 0 => 0
  | n + 1 => triNat n + (n + 1)

/-- `outerBody` never re-enters its start state while reading a `mark` (the
    loop's exit condition is never met mid-body): at step 0 the head is the
    entry `one ≠ mark`; for steps ≥ 1 the leading 1-step `walkRightToOne` has
    redirected past the start state. The load-bearing role of the prefix. -/
theorem outerBody_noexit (left right : List Symbol) :
    ∀ i, ¬ ((steps outerBody
          ⟨MachineState.running outerBody.start, ⟨left, Symbol.one, right⟩⟩ i).state
        = MachineState.running outerBody.start
      ∧ (steps outerBody
          ⟨MachineState.running outerBody.start, ⟨left, Symbol.one, right⟩⟩ i).tape.read = Symbol.mark) := by
  intro i ⟨hstate, hread⟩
  cases i with
  | zero =>
      rw [steps_zero] at hread
      simp [Tape.read] at hread
  | succ k =>
      have hacc : (steps walkRightToOne
          ⟨MachineState.running walkRightToOne.start, ⟨left, Symbol.one, right⟩⟩ 1).state
          = MachineState.halted HaltState.accept :=
        congrArg Config.state (step_walkRightToOne_stop ⟨left, Symbol.one, right⟩ (Or.inl rfl))
      exact seq_state_ne_start_after_one walkRightToOne
        (seq innerLoop (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
          (seq resetDecrement (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce walkRightToOne))))))))
        ⟨left, Symbol.one, right⟩ hacc k hstate

theorem outerLoop_run : ∀ (gaps : List (List Symbol)) (cbt xrev fgap : List Symbol) (z : Nat) (Rtail : List Symbol),
    (∀ s ∈ cbt, s = Symbol.blank) → (∀ g ∈ gaps, ∀ s ∈ g, s = Symbol.blank) → (∀ s ∈ fgap, s = Symbol.blank) →
    xrev ≠ [] → (∀ s ∈ xrev, s ≠ Symbol.mark) →
    ∃ (N : Nat) (cfin : List Symbol), (∀ s ∈ cfin, s = Symbol.blank) ∧ cfin ≠ [] ∧
      steps outerLoop
        ⟨MachineState.running outerBody.start,
          ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
            Symbol.one, counterTail gaps fgap ++ Symbol.mark :: Rtail⟩⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨cfin.reverse ++ Symbol.mark ::
              (xrev ++ Symbol.mark :: List.replicate (z + triNat (gaps.length + 1)) Symbol.zero),
              Symbol.mark, Rtail⟩⟩
      ∧ (∀ i < N, ∃ q, (steps outerLoop
          ⟨MachineState.running outerBody.start,
            ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail gaps fgap ++ Symbol.mark :: Rtail⟩⟩ i).state = MachineState.running q) := by
  intro gaps
  induction gaps with
  | nil =>
      intro cbt xrev fgap z Rtail h_cbt h_gaps h_fgap h_xrev_ne h_xrev_mf
      obtain ⟨M, hMcfg, hMrun⟩ := outerBody_run_nil cbt xrev fgap z Rtail h_cbt h_fgap h_xrev_ne h_xrev_mf
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
        cases M with
        | zero => rw [steps_zero] at hMcfg; exact absurd (congrArg Config.state hMcfg) (by simp)
        | succ N => exact ⟨N, rfl⟩
      have hrun' : ∀ i ≤ N, ∃ q, (steps outerBody
          ⟨MachineState.running outerBody.start,
            ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ i).state = MachineState.running q :=
        fun i hi => hMrun i (by omega)
      have hnoexit := outerBody_noexit
        ((Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero))
        (counterTail [] fgap ++ Symbol.mark :: Rtail)
      refine ⟨(N + 1) + 1, cbt ++ Symbol.blank :: Symbol.blank :: fgap, ?_, ?_, ?_, ?_⟩
      · intro s hs
        simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hc | rfl | rfl | hf
        · exact h_cbt s hc
        · rfl
        · rfl
        · exact h_fgap s hf
      · exact fun h => by simpa using congrArg List.length h
      · unfold outerLoop
        rw [steps_add, loop_with_exit_runs_body_then_loops outerBody Symbol.mark _ N hrun'
            (fun i hi => hnoexit i) (congrArg Config.state hMcfg),
          show (steps outerBody
              ⟨MachineState.running outerBody.start,
                ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
                  Symbol.one, counterTail [] fgap ++ Symbol.mark :: Rtail⟩⟩ (N + 1)).tape
              = ⟨(cbt ++ Symbol.blank :: Symbol.blank :: fgap).reverse ++ Symbol.mark ::
                  (xrev ++ Symbol.mark :: List.replicate (z + 1) Symbol.zero), Symbol.mark, Rtail⟩
            from congrArg Config.tape hMcfg]
        rw [show z + triNat (([] : List (List Symbol)).length + 1) = z + 1 from by simp [triNat]]
        exact step_loop_with_exit_exit outerBody Symbol.mark _ rfl
      · intro i hi
        exact loop_with_exit_running_single outerBody Symbol.mark _ N hrun'
          (fun i hi => hnoexit i) (congrArg Config.state hMcfg) i (by omega)
  | cons g gs ih =>
      intro cbt xrev fgap z Rtail h_cbt h_gaps h_fgap h_xrev_ne h_xrev_mf
      have h_g : ∀ s ∈ g, s = Symbol.blank := h_gaps g (by simp)
      have h_gs : ∀ g' ∈ gs, ∀ s ∈ g', s = Symbol.blank :=
        fun g' hg' => h_gaps g' (List.mem_cons_of_mem g hg')
      obtain ⟨M, hMcfg, hMrun⟩ := outerBody_run_cons cbt g xrev gs fgap z Rtail h_cbt h_g h_gs h_fgap h_xrev_ne h_xrev_mf
      obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
        cases M with
        | zero => rw [steps_zero] at hMcfg; exact absurd (congrArg Config.state hMcfg) (by simp)
        | succ N => exact ⟨N, rfl⟩
      obtain ⟨cbt'', hcb''_eq, hcb''_blank⟩ :
          ∃ t, (cbt ++ Symbol.blank :: Symbol.blank :: g = Symbol.blank :: t) ∧ (∀ s ∈ t, s = Symbol.blank) := by
        cases cbt with
        | nil => exact ⟨Symbol.blank :: g, rfl, by
            intro s hs; rcases List.mem_cons.mp hs with h | h
            · exact h
            · exact h_g s h⟩
        | cons c cs =>
            have hc : c = Symbol.blank := h_cbt c (by simp)
            refine ⟨cs ++ Symbol.blank :: Symbol.blank :: g, by rw [hc]; rfl, ?_⟩
            intro s hs; simp only [List.mem_append, List.mem_cons] at hs
            rcases hs with hcs | rfl | rfl | hg
            · exact h_cbt s (by simp [hcs])
            · rfl
            · rfl
            · exact h_g s hg
      obtain ⟨M'', cfin, hcfin_blank, hcfin_ne, hM''cfg, hM''run⟩ :=
        ih cbt'' xrev fgap (z + (g :: gs).length + 1) Rtail hcb''_blank h_gs h_fgap h_xrev_ne h_xrev_mf
      have hrun' : ∀ i ≤ N, ∃ q, (steps outerBody
          ⟨MachineState.running outerBody.start,
            ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩⟩ i).state = MachineState.running q :=
        fun i hi => hMrun i (by omega)
      have hnoexit := outerBody_noexit
        ((Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero))
        (counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail)
      have h_iter : steps outerLoop
          ⟨MachineState.running outerBody.start,
            ⟨(Symbol.blank :: cbt).reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate z Symbol.zero),
              Symbol.one, counterTail (g :: gs) fgap ++ Symbol.mark :: Rtail⟩⟩ (N + 1)
          = ⟨MachineState.running outerBody.start,
              ⟨(Symbol.blank :: cbt'').reverse ++ Symbol.mark ::
                (xrev ++ Symbol.mark :: List.replicate (z + (g :: gs).length + 1) Symbol.zero),
                Symbol.one, counterTail gs fgap ++ Symbol.mark :: Rtail⟩⟩ := by
        unfold outerLoop
        rw [loop_with_exit_runs_body_then_loops outerBody Symbol.mark _ N hrun'
            (fun i hi => hnoexit i) (congrArg Config.state hMcfg)]
        congr 1
        rw [congrArg Config.tape hMcfg, hcb''_eq]
      refine ⟨(N + 1) + M'', cfin, hcfin_blank, hcfin_ne, ?_, ?_⟩
      · rw [steps_add, h_iter]
        refine hM''cfg.trans ?_
        rw [show (z + (g :: gs).length + 1) + triNat (gs.length + 1)
              = z + triNat ((g :: gs).length + 1) from by
            simp only [List.length_cons, triNat]; omega]
      · intro i hi
        rcases Nat.lt_or_ge i (N + 1) with hlt | hge
        · exact loop_with_exit_running_single outerBody Symbol.mark _ N hrun'
            (fun i hi => hnoexit i) (congrArg Config.state hMcfg) i (by omega)
        · obtain ⟨i', rfl⟩ : ∃ i', i = (N + 1) + i' := ⟨i - (N + 1), by omega⟩
          rw [steps_add, h_iter]
          exact hM''run i' (by omega)


-- ============================================================================
-- Section 74: staticAndCleanup (item 8)
-- ============================================================================

/-- run-form of `walkLeftToNonblank`: from head on `blank` with `K` more leading
    blanks then the first nonblank `fnb`, after `K+2` steps halt on `fnb`. -/
theorem walkLeftToNonblank_run (right : List Symbol) (K : Nat) (fnb : Symbol) (rest : List Symbol)
    (h_fnb : fnb ≠ Symbol.blank) :
    ∃ N, steps walkLeftToNonblank
        ⟨MachineState.running walkLeftToNonblank.start,
          ⟨List.replicate K Symbol.blank ++ [fnb] ++ rest, Symbol.blank, right⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨rest, fnb, List.replicate (K + 1) Symbol.blank ++ right⟩⟩
    ∧ (∀ i < N, ∃ q, (steps walkLeftToNonblank
        ⟨MachineState.running walkLeftToNonblank.start,
          ⟨List.replicate K Symbol.blank ++ [fnb] ++ rest, Symbol.blank, right⟩⟩ i).state
        = MachineState.running q) :=
  run_of_parts walkLeftToNonblank
    ⟨MachineState.running ⟨0, by omega⟩, ⟨List.replicate K Symbol.blank ++ [fnb] ++ rest, Symbol.blank, right⟩⟩
    (K + 2) ⟨rest, fnb, List.replicate (K + 1) Symbol.blank ++ right⟩
    (walkLeftToNonblank_acceptsAt K fnb rest h_fnb)
    (walkLeftToNonblank_tape_at K fnb rest h_fnb)
    (fun i hi => ⟨⟨0, by omega⟩, walkLeftToNonblank_running_at i right K fnb rest h_fnb (by omega)⟩)

/-- All-blank list reversed and one blank appended is a `replicate`. -/
theorem allblank_reverse_snoc (l : List Symbol) (h : ∀ s ∈ l, s = Symbol.blank) :
    l.reverse ++ [Symbol.blank] = List.replicate (l.length + 1) Symbol.blank := by
  have hl : l = List.replicate l.length Symbol.blank := by
    induction l with
    | nil => rfl
    | cons a as ih =>
        have ha : a = Symbol.blank := h a (by simp)
        have has : ∀ s ∈ as, s = Symbol.blank := fun s hs => h s (by simp [hs])
        rw [List.length_cons, List.replicate_succ, ← ih has, ha]
  rw [hl, List.reverse_replicate, List.length_replicate, ← List.replicate_succ']

/-- Nav-prefix: `moveLeftOnce ; walkLeftToMark` lands head on the previous mark
    (M_d), region pushed into the right. Two-machine analog of `nav_prefix_run`
    without the trailing `moveRightOnce`. -/
theorem mlwtm_prefix_run {k : Nat} (REST : TM k)
    (C Lrest Rtail : List Symbol) (tfin : Tape) (h_ne : C ≠ [])
    (h_mf : ∀ s ∈ C, s ≠ Symbol.mark)
    (hREST : ∃ N, steps REST
        ⟨MachineState.running REST.start, ⟨Lrest, Symbol.mark, C ++ Symbol.mark :: Rtail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, tfin⟩
      ∧ (∀ i < N, ∃ q, (steps REST
        ⟨MachineState.running REST.start, ⟨Lrest, Symbol.mark, C ++ Symbol.mark :: Rtail⟩⟩ i).state
        = MachineState.running q)) :
    ∃ N, steps (seq moveLeftOnce (seq walkLeftToMark REST))
        ⟨MachineState.running (seq moveLeftOnce (seq walkLeftToMark REST)).start,
          ⟨C.reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, tfin⟩
    ∧ (∀ i < N, ∃ q, (steps (seq moveLeftOnce (seq walkLeftToMark REST))
        ⟨MachineState.running (seq moveLeftOnce (seq walkLeftToMark REST)).start,
          ⟨C.reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩⟩ i).state
        = MachineState.running q) := by
  obtain ⟨cInit, cLast, hC⟩ : ∃ a b, C = a ++ [b] :=
    (List.eq_nil_or_concat C).resolve_left h_ne |>.imp fun l ⟨b, h⟩ => ⟨b, by rw [h, List.concat_eq_append]⟩
  have hcLast_nm : cLast ≠ Symbol.mark := h_mf cLast (by rw [hC]; simp)
  have hcInit_mf : ∀ s ∈ cInit, s ≠ Symbol.mark := fun s hs => h_mf s (by rw [hC]; simp [hs])
  have hCrev : C.reverse = cLast :: cInit.reverse := by rw [hC, List.reverse_append]; simp
  have hA := run_of_step moveLeftOnce
      (⟨C.reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩ : Tape)
      (⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩ : Tape)
      ((step_moveLeftOnce _).trans (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
        (by rw [hCrev]; simp [Tape.moveLeft])))
  have hB := walkLeftToMark_run cInit.reverse (Symbol.mark :: Rtail) cLast Lrest hcLast_nm
    (fun s hs => hcInit_mf s ((List.mem_reverse).mp hs))
  rw [show (cInit.reverse).reverse ++ cLast :: Symbol.mark :: Rtail
        = C ++ Symbol.mark :: Rtail from by rw [List.reverse_reverse, hC]; simp] at hB
  have hB_REST := seq_run_compose walkLeftToMark REST
    (⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩ : Tape)
    (⟨Lrest, Symbol.mark, C ++ Symbol.mark :: Rtail⟩ : Tape) tfin hB hREST
  exact seq_run_compose moveLeftOnce (seq walkLeftToMark REST)
    (⟨C.reverse ++ Symbol.mark :: Lrest, Symbol.mark, Rtail⟩ : Tape)
    (⟨cInit.reverse ++ Symbol.mark :: Lrest, cLast, Symbol.mark :: Rtail⟩ : Tape) tfin hA hB_REST


theorem wah_stay_run (s : Symbol) (l : List Symbol) (h : Symbol) (r : List Symbol) :
    ∃ N, steps (writeAndHalt s Direction.stay)
        ⟨MachineState.running (writeAndHalt s Direction.stay).start, ⟨l, h, r⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨l, s, r⟩⟩
    ∧ (∀ i < N, ∃ q, (steps (writeAndHalt s Direction.stay)
        ⟨MachineState.running (writeAndHalt s Direction.stay).start, ⟨l, h, r⟩⟩ i).state
        = MachineState.running q) :=
  run_of_step (writeAndHalt s Direction.stay) ⟨l, h, r⟩ ⟨l, s, r⟩
    (step_writeAndHalt s Direction.stay ⟨l, h, r⟩)

/-- `moveRightOnce` from the far-left implicit blank onto the first right cell. -/
theorem mroNil_run (a : Symbol) (rs : List Symbol) :
    ∃ N, steps moveRightOnce ⟨MachineState.running moveRightOnce.start, ⟨[], Symbol.blank, a :: rs⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨[Symbol.blank], a, rs⟩⟩
    ∧ (∀ i < N, ∃ q, (steps moveRightOnce
        ⟨MachineState.running moveRightOnce.start, ⟨[], Symbol.blank, a :: rs⟩⟩ i).state
        = MachineState.running q) :=
  run_of_step moveRightOnce ⟨[], Symbol.blank, a :: rs⟩ ⟨[Symbol.blank], a, rs⟩
    ((step_moveRightOnce _).trans (congrArg (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
      (by simp [Tape.moveRight])))

theorem replicate_append_cons (n : Nat) (a : Symbol) (Y : List Symbol) :
    List.replicate n a ++ a :: Y = a :: (List.replicate n a ++ Y) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.cons_append, ih]

theorem rest2_run (c : Nat) (h_c : 0 < c) (cfin xt : List Symbol) (xh : Symbol)
    (K' : Nat) (Rtail : List Symbol)
    (h_cfin : ∀ s ∈ cfin, s = Symbol.blank)
    (h_xnb : ∀ s ∈ (xh :: xt), s ≠ Symbol.blank) (h_xmf : ∀ s ∈ (xh :: xt), s ≠ Symbol.mark) :
    ∃ N, steps (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros c)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce))))))))))
        ⟨MachineState.running (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros c)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce)))))))))).start,
          ⟨List.replicate K' Symbol.zero, Symbol.mark,
            (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨[Symbol.blank], Symbol.zero,
            List.replicate (c + K' - 1) Symbol.zero ++ (xh :: xt).reverse
              ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩⟩
    ∧ (∀ i < N, ∃ q, (steps (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros c)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce))))))))))
        ⟨MachineState.running (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros c)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce)))))))))).start,
          ⟨List.replicate K' Symbol.zero, Symbol.mark,
            (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩⟩ i).state
        = MachineState.running q) := by
  have h_xh_nb : xh ≠ Symbol.blank := h_xnb xh (by simp)
  have h_xt_nb : ∀ s ∈ xt, s ≠ Symbol.blank := fun s hs => h_xnb s (by simp [hs])
  have h_xrev_mf : ∀ s ∈ (xh :: xt).reverse, s ≠ Symbol.mark :=
    fun s hs => h_xmf s ((List.mem_reverse).mp hs)
  have h_cfin_mf : ∀ s ∈ cfin, s ≠ Symbol.mark := fun s hs => by rw [h_cfin s hs]; decide
  -- ===== leaf runs =====
  have h5 := wah_stay_run Symbol.zero (List.replicate K' Symbol.zero) Symbol.mark
    ((xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail))
  have h6 := walkRightToMark_run (List.replicate K' Symbol.zero) (xh :: xt).reverse Symbol.zero
    (cfin ++ Symbol.mark :: Rtail) (by decide) h_xrev_mf
  rw [List.reverse_reverse] at h6
  have h7 := wah_stay_run Symbol.blank ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero)
    Symbol.mark (cfin ++ Symbol.mark :: Rtail)
  have h8 := walkRightToMark_run ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero) cfin
    Symbol.blank Rtail (by decide) h_cfin_mf
  have h9 := wah_stay_run Symbol.blank
    (cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero))
    Symbol.mark Rtail
  have h10 := walkLeftToNonblank_run Rtail (cfin.length + 1) xh
    (xt ++ Symbol.zero :: List.replicate K' Symbol.zero) h_xh_nb
  rw [show List.replicate (cfin.length + 1) Symbol.blank ++ [xh]
        ++ (xt ++ Symbol.zero :: List.replicate K' Symbol.zero)
      = cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero) from by
      rw [← allblank_reverse_snoc cfin h_cfin]; simp [List.append_assoc]] at h10
  have h11 := walkLeftToBlank_run (xt ++ Symbol.zero :: List.replicate K' Symbol.zero)
    (List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) xh h_xh_nb
    (by intro s hs; simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with h | rfl | h
        · exact h_xt_nb s h
        · decide
        · rw [List.eq_of_mem_replicate h]; decide)
  rw [show (xt ++ Symbol.zero :: List.replicate K' Symbol.zero).reverse ++ [xh]
        ++ (List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
      = Symbol.zero :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) from by
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc, replicate_append_cons]] at h11
  have h12 := mroNil_run Symbol.zero (List.replicate K' Symbol.zero ++ (xh :: xt).reverse
      ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
  have h13 := prependKZeros_run c h_c [Symbol.blank] Symbol.zero
    (List.replicate K' Symbol.zero ++ (xh :: xt).reverse
      ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
  rw [show ([Symbol.blank] : List Symbol).drop c = [] from
      List.drop_eq_nil_of_le (by simp; omega)] at h13
  have hmerge : List.replicate (c - 1) Symbol.zero ++ Symbol.zero :: List.replicate K' Symbol.zero
      = List.replicate (c + K') Symbol.zero := by
    rw [replicate_append_cons, List.replicate_append_replicate, ← List.replicate_succ]
    congr 1; omega
  rw [show List.replicate (c - 1) Symbol.zero ++ Symbol.zero
        :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
      = List.replicate (c + K') Symbol.zero ++ (xh :: xt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail from by
      simp only [List.append_assoc]
      rw [← List.cons_append, ← List.append_assoc, hmerge]] at h13
  have h14 := wah_stay_run Symbol.blank ([] : List Symbol) Symbol.zero
    (List.replicate (c + K') Symbol.zero ++ (xh :: xt).reverse
      ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
  have h15 := mroNil_run Symbol.zero (List.replicate (c + K' - 1) Symbol.zero ++ (xh :: xt).reverse
      ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
  have hmerge15 : Symbol.zero :: List.replicate (c + K' - 1) Symbol.zero
      = List.replicate (c + K') Symbol.zero := by rw [← List.replicate_succ]; congr 1; omega
  rw [show Symbol.zero :: (List.replicate (c + K' - 1) Symbol.zero ++ (xh :: xt).reverse
        ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
      = List.replicate (c + K') Symbol.zero ++ (xh :: xt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail from by
      simp only [List.append_assoc]
      rw [← List.cons_append, hmerge15]] at h15
  -- ===== compose inside-out =====
  have hC14 := seq_run_compose (writeAndHalt Symbol.blank Direction.stay) moveRightOnce _ _ _ h14 h15
  have hC13 := seq_run_compose (prependKZeros c) _ _ _ _ h13 hC14
  have hC12 := seq_run_compose moveRightOnce _ _ _ _ h12 hC13
  have hC11 := seq_run_compose walkLeftToBlank _ _ _ _ h11 hC12
  have hC10 := seq_run_compose walkLeftToNonblank _ _ _ _ h10 hC11
  have hC9 := seq_run_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ h9 hC10
  have hC8 := seq_run_compose walkRightToMark _ _ _ _ h8 hC9
  have hC7 := seq_run_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ h7 hC8
  have hC6 := seq_run_compose walkRightToMark _ _ _ _ h6 hC7
  exact seq_run_compose (writeAndHalt Symbol.zero Direction.stay) _ _ _ _ h5 hC6

theorem staticAndCleanup_run (c : Nat) (h_c : 0 < c) (cfin xrev : List Symbol)
    (K' : Nat) (Rtail : List Symbol)
    (h_cfin_ne : cfin ≠ []) (h_cfin : ∀ s ∈ cfin, s = Symbol.blank)
    (h_xrev_ne : xrev ≠ [])
    (h_xnb : ∀ s ∈ xrev, s ≠ Symbol.blank) (h_xmf : ∀ s ∈ xrev, s ≠ Symbol.mark) :
    ∃ N, steps (staticAndCleanup c)
        ⟨MachineState.running (staticAndCleanup c).start,
          ⟨cfin.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate K' Symbol.zero),
            Symbol.mark, Rtail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨[Symbol.blank], Symbol.zero,
            List.replicate (c + K' - 1) Symbol.zero ++ xrev.reverse
              ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩⟩
    ∧ (∀ i < N, ∃ q, (steps (staticAndCleanup c)
        ⟨MachineState.running (staticAndCleanup c).start,
          ⟨cfin.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate K' Symbol.zero),
            Symbol.mark, Rtail⟩⟩ i).state = MachineState.running q) := by
  obtain ⟨xh, xt, rfl⟩ : ∃ a b, xrev = a :: b := by
    cases xrev with | nil => exact absurd rfl h_xrev_ne | cons a b => exact ⟨a, b, rfl⟩
  have h_xrev_mf : ∀ s ∈ (xh :: xt).reverse, s ≠ Symbol.mark :=
    fun s hs => h_xmf s ((List.mem_reverse).mp hs)
  have h_cfin_mf : ∀ s ∈ cfin, s ≠ Symbol.mark := fun s hs => by rw [h_cfin s hs]; decide
  have hREST2 := rest2_run c h_c cfin xt xh K' Rtail h_cfin h_xnb h_xmf
  have hREST1 := mlwtm_prefix_run _ (xh :: xt).reverse (List.replicate K' Symbol.zero)
    (cfin ++ Symbol.mark :: Rtail) _ (by simp) h_xrev_mf hREST2
  rw [List.reverse_reverse] at hREST1
  exact mlwtm_prefix_run _ cfin ((xh :: xt) ++ Symbol.mark :: List.replicate K' Symbol.zero) Rtail _
    h_cfin_ne h_cfin_mf hREST1


-- ============================================================================
-- Section 75: counterPrependerCore assembly (item 9)
-- ============================================================================

theorem gapPat_cons (n : Nat) : gapPat (n + 1) = Symbol.blank :: Symbol.one :: gapPat n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have e : gapPat (k + 1) ++ [Symbol.blank, Symbol.one]
          = (Symbol.blank :: Symbol.one :: gapPat k) ++ [Symbol.blank, Symbol.one] := by rw [ih]
      show gapPat (k + 1) ++ [Symbol.blank, Symbol.one] = Symbol.blank :: Symbol.one :: gapPat (k + 1)
      rw [e]; rfl

theorem counterTail_blank_gaps (k : Nat) :
    ∀ (rest : List (List Symbol)) (fgap : List Symbol),
      counterTail (List.replicate k [Symbol.blank] ++ rest) fgap = gapPat k ++ counterTail rest fgap := by
  induction k with
  | zero => intro rest fgap; rfl
  | succ k ih =>
      intro rest fgap
      show counterTail ([Symbol.blank] :: (List.replicate k [Symbol.blank] ++ rest)) fgap = _
      rw [counterTail, ih rest fgap, gapPat_cons]; rfl

theorem counterTail_empty_gaps (c : Nat) (fgap : List Symbol) :
    counterTail (List.replicate c ([] : List Symbol)) fgap = List.replicate c Symbol.one ++ fgap := by
  induction c with
  | zero => rfl
  | succ k ih =>
      show counterTail (([] : List Symbol) :: List.replicate k []) fgap = _
      rw [counterTail, ih, List.replicate_succ]; rfl

def cpcGaps (m c : Nat) : List (List Symbol) := List.replicate m [Symbol.blank] ++ List.replicate c []

theorem counterTail_cpcGaps (m c : Nat) :
    counterTail (cpcGaps m c) [] = gapPat m ++ List.replicate c Symbol.one := by
  rw [cpcGaps, counterTail_blank_gaps, counterTail_empty_gaps]; simp

theorem ys_props (b : Bit) (rest : List Bit) :
    (((b :: rest).map bitToSymbol).reverse ≠ [])
    ∧ (∀ s ∈ ((b :: rest).map bitToSymbol).reverse, s ≠ Symbol.blank)
    ∧ (∀ s ∈ ((b :: rest).map bitToSymbol).reverse, s ≠ Symbol.mark) := by
  refine ⟨by simp, ?_, ?_⟩ <;>
  · intro s hs
    rw [List.mem_reverse] at hs
    rcases List.mem_map.mp hs with ⟨bit, _, rfl⟩
    cases bit <;> decide


theorem counterPrependerCore_run (c : Nat) (h_c : 0 < c) (b : Bit) (rest : List Bit) :
    ∃ (N : Nat) (cfin : List Symbol), (∀ s ∈ cfin, s = Symbol.blank) ∧
      steps (counterPrependerCore c)
          ⟨MachineState.running (counterPrependerCore c).start, initTape (b :: rest)⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨[Symbol.blank], Symbol.zero,
              List.replicate (c + triNat (((b :: rest).map bitToSymbol).length + c) - 1) Symbol.zero
                ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩⟩
      ∧ (∀ i < N, ∃ q, (steps (counterPrependerCore c)
          ⟨MachineState.running (counterPrependerCore c).start, initTape (b :: rest)⟩ i).state
          = MachineState.running q) := by
  obtain ⟨y, yt, hys⟩ : ∃ y yt, ((b :: rest).map bitToSymbol).reverse = y :: yt := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exact absurd h (by simp)
    | cons y yt => exact ⟨y, yt, rfl⟩
  obtain ⟨_, h_ys_nb, h_ys_mf⟩ := ys_props b rest
  rw [hys] at h_ys_nb h_ys_mf
  have h_ys_ne : (y :: yt) ≠ [] := by simp
  have hgaps_blank : ∀ g ∈ cpcGaps yt.length c, ∀ s ∈ g, s = Symbol.blank := by
    intro g hg s hs
    rw [cpcGaps] at hg; simp only [List.mem_append] at hg
    rcases hg with hb | he
    · rw [List.eq_of_mem_replicate hb] at hs; simpa using hs
    · rw [List.eq_of_mem_replicate he] at hs; simp at hs
  have hKlen : (cpcGaps yt.length c).length + 1 = ((b :: rest).map bitToSymbol).length + c := by
    have hl : ((b :: rest).map bitToSymbol).length = yt.length + 1 := by
      rw [← List.length_reverse, hys]; simp
    rw [cpcGaps]; simp only [List.length_append, List.length_replicate]; omega
  have hxs : (y :: yt).reverse = (b :: rest).map bitToSymbol := by rw [← hys, List.reverse_reverse]
  have hCeq : Symbol.blank :: Symbol.one :: counterTail (cpcGaps yt.length c) []
      = gapPat (yt.length + 1) ++ List.replicate c Symbol.one := by
    rw [counterTail_cpcGaps, gapPat_cons]; rfl
  -- abbreviations for the prepend count K'
  -- outer loop
  obtain ⟨Mol, cfin, h_cfin_blank, h_cfin_ne, hOLcfg, hOLrun⟩ :=
    outerLoop_run (cpcGaps yt.length c) [] (y :: yt) [] 0 []
      (by intro s hs; simp at hs) hgaps_blank (by intro s hs; simp at hs) h_ys_ne h_ys_mf
  -- static cleanup, with K' chosen as the target value
  have hStatic := staticAndCleanup_run c h_c cfin (y :: yt)
    (triNat (((b :: rest).map bitToSymbol).length + c)) []
    h_cfin_ne h_cfin_blank h_ys_ne h_ys_nb h_ys_mf
  rw [hxs, List.append_nil] at hStatic
  -- outerLoop output config bridged to staticAndCleanup entry (0 + K' = K', via hKlen)
  have h1 : ∃ N, steps outerLoop
      ⟨MachineState.running outerBody.start,
        ⟨(Symbol.blank :: ([] : List Symbol)).reverse ++ Symbol.mark
          :: ((y :: yt) ++ Symbol.mark :: List.replicate 0 Symbol.zero),
          Symbol.one, counterTail (cpcGaps yt.length c) [] ++ Symbol.mark :: []⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨cfin.reverse ++ Symbol.mark :: ((y :: yt) ++ Symbol.mark
            :: List.replicate (triNat (((b :: rest).map bitToSymbol).length + c)) Symbol.zero),
            Symbol.mark, []⟩⟩
      ∧ (∀ i < N, ∃ q, (steps outerLoop
        ⟨MachineState.running outerBody.start,
          ⟨(Symbol.blank :: ([] : List Symbol)).reverse ++ Symbol.mark
            :: ((y :: yt) ++ Symbol.mark :: List.replicate 0 Symbol.zero),
            Symbol.one, counterTail (cpcGaps yt.length c) [] ++ Symbol.mark :: []⟩⟩ i).state
        = MachineState.running q) := by
    refine ⟨Mol, ?_, hOLrun⟩
    rw [hOLcfg, Nat.zero_add, hKlen]
  -- compose outerLoop ; staticAndCleanup
  have hC := seq_run_compose outerLoop (staticAndCleanup c) _ _ _ h1 hStatic
  -- leading walkRightToOne (positions on the leftmost one)
  have hWRTO := walkRightToOne_run [] (Symbol.mark :: ((y :: yt) ++ [Symbol.mark])) Symbol.blank
    Symbol.one (counterTail (cpcGaps yt.length c) [] ++ [Symbol.mark]) (Or.inl rfl)
    (by intro s hs; simp at hs) (Or.inl rfl)
  have hWRTO_C := seq_run_compose walkRightToOne (seq outerLoop (staticAndCleanup c)) _ _ _ hWRTO hC
  -- nav prefix (moveLeftOnce ; walkLeftToMark ; moveRightOnce)
  have h_C_mf : ∀ s ∈ Symbol.blank :: (Symbol.one :: counterTail (cpcGaps yt.length c) []), s ≠ Symbol.mark := by
    intro s hs
    rw [hCeq] at hs
    simp only [List.mem_append] at hs
    rcases hs with hg | ho
    · -- s ∈ gapPat (yt.length+1) : blanks and ones
      have : ∀ k, ∀ t ∈ gapPat k, t = Symbol.blank ∨ t = Symbol.one := by
        intro k; induction k with
        | zero => intro t ht; simp [gapPat] at ht
        | succ k ih => intro t ht; rw [gapPat_cons] at ht
                       rcases List.mem_cons.mp ht with rfl | ht2
                       · exact Or.inl rfl
                       · rcases List.mem_cons.mp ht2 with rfl | ht3
                         · exact Or.inr rfl
                         · exact ih t ht3
      rcases this _ s hg with h | h <;> rw [h] <;> decide
    · rw [List.eq_of_mem_replicate ho]; decide
  have hNav := nav_prefix_run (seq walkRightToOne (seq outerLoop (staticAndCleanup c)))
    Symbol.blank (Symbol.one :: counterTail (cpcGaps yt.length c) [])
    ((y :: yt) ++ [Symbol.mark]) [] _ h_C_mf hWRTO_C
  -- bridge nav input to seedC output
  rw [show (Symbol.blank :: (Symbol.one :: counterTail (cpcGaps yt.length c) [])).reverse
        ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark])
      = List.replicate c Symbol.one ++ (gapPat (y :: yt).length).reverse
          ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]) from by
      rw [show Symbol.blank :: (Symbol.one :: counterTail (cpcGaps yt.length c) [])
            = gapPat (yt.length + 1) ++ List.replicate c Symbol.one from hCeq]
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc]] at hNav
  -- seedC
  have hSeed := seedC_run c (y :: yt) yt.length
  have hSeedNav := seq_run_compose (seedC c)
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq walkRightToOne (seq outerLoop (staticAndCleanup c)))))) _ _ _ hSeed hNav
  -- phase3b1
  have hPhase := phase3b1_run b rest
  rw [hys] at hPhase
  obtain ⟨P, hPhalt, hPrun⟩ := seq_run_compose phase3b1
    (seq (seedC c) (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq walkRightToOne (seq outerLoop (staticAndCleanup c))))))) _ _ _ hPhase hSeedNav
  exact ⟨P, cfin, h_cfin_blank, hPhalt, hPrun⟩

-- ============================================================================
-- Section 76: c = 0 cleanup tail (for the s-m-n discharge edge case)
-- ============================================================================

/-- `moveRightOnce` from any left `L`: `⟨L, h, a::rs⟩ → ⟨h::L, a, rs⟩`. -/
theorem mro_run (L : List Symbol) (h a : Symbol) (rs : List Symbol) :
    ∃ N, steps moveRightOnce ⟨MachineState.running moveRightOnce.start, ⟨L, h, a :: rs⟩⟩ N
      = ⟨MachineState.halted HaltState.accept, ⟨h :: L, a, rs⟩⟩
    ∧ (∀ i < N, ∃ q, (steps moveRightOnce
        ⟨MachineState.running moveRightOnce.start, ⟨L, h, a :: rs⟩⟩ i).state
        = MachineState.running q) :=
  run_of_step moveRightOnce ⟨L, h, a :: rs⟩ ⟨h :: L, a, rs⟩
    ((step_moveRightOnce _).trans (congrArg
      (fun tp => (⟨MachineState.halted HaltState.accept, tp⟩ : Config 1))
      (by simp [Tape.moveRight])))

/-- `prependKZeros 0` run-form: a tape-preserving 1-step accept (no-op). -/
theorem prependKZeros_zero_run' (t : Tape) :
    ∃ N, steps (prependKZeros 0) ⟨MachineState.running (prependKZeros 0).start, t⟩ N
      = ⟨MachineState.halted HaltState.accept, t⟩
    ∧ (∀ i < N, ∃ q, (steps (prependKZeros 0)
        ⟨MachineState.running (prependKZeros 0).start, t⟩ i).state = MachineState.running q) :=
  run_of_step (prependKZeros 0) t t (by
    show step (prependKZeros 0) ⟨MachineState.running (prependKZeros 0).start, t⟩ = _
    unfold step
    simp [prependKZeros, applyMove, Tape.write_read])

/-- **`rest2_run` for `c = 0`** (the cleanup tail with the `prependKZeros 0`
    no-op). Differs from `rest2_run` only in the output's LEFT part: `[blank,
    blank]` (two blanks: the original `[blank]` plus the `wah blank ; moveRight`)
    instead of `[blank]`. Requires `0 < K'` (the no-op + moveRight needs a zero to
    land on). -/
theorem rest2_run_zero (cfin xt : List Symbol) (xh : Symbol)
    (K' : Nat) (hK' : 0 < K') (Rtail : List Symbol)
    (h_cfin : ∀ s ∈ cfin, s = Symbol.blank)
    (h_xnb : ∀ s ∈ (xh :: xt), s ≠ Symbol.blank) (h_xmf : ∀ s ∈ (xh :: xt), s ≠ Symbol.mark) :
    ∃ N, steps (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 0)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce))))))))))
        ⟨MachineState.running (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 0)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce)))))))))).start,
          ⟨List.replicate K' Symbol.zero, Symbol.mark,
            (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
            List.replicate (K' - 1) Symbol.zero ++ (xh :: xt).reverse
              ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩⟩
    ∧ (∀ i < N, ∃ q, (steps (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 0)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce))))))))))
        ⟨MachineState.running (seq (writeAndHalt Symbol.zero Direction.stay) (seq walkRightToMark
            (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkRightToMark
              (seq (writeAndHalt Symbol.blank Direction.stay) (seq walkLeftToNonblank
                (seq walkLeftToBlank (seq moveRightOnce (seq (prependKZeros 0)
                  (seq (writeAndHalt Symbol.blank Direction.stay) moveRightOnce)))))))))).start,
          ⟨List.replicate K' Symbol.zero, Symbol.mark,
            (xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail)⟩⟩ i).state
        = MachineState.running q) := by
  have h_xh_nb : xh ≠ Symbol.blank := h_xnb xh (by simp)
  have h_xt_nb : ∀ s ∈ xt, s ≠ Symbol.blank := fun s hs => h_xnb s (by simp [hs])
  have h_xrev_mf : ∀ s ∈ (xh :: xt).reverse, s ≠ Symbol.mark :=
    fun s hs => h_xmf s ((List.mem_reverse).mp hs)
  have h_cfin_mf : ∀ s ∈ cfin, s ≠ Symbol.mark := fun s hs => by rw [h_cfin s hs]; decide
  -- ===== leaf runs (h5–h12 identical to rest2_run; c-independent) =====
  have h5 := wah_stay_run Symbol.zero (List.replicate K' Symbol.zero) Symbol.mark
    ((xh :: xt).reverse ++ Symbol.mark :: (cfin ++ Symbol.mark :: Rtail))
  have h6 := walkRightToMark_run (List.replicate K' Symbol.zero) (xh :: xt).reverse Symbol.zero
    (cfin ++ Symbol.mark :: Rtail) (by decide) h_xrev_mf
  rw [List.reverse_reverse] at h6
  have h7 := wah_stay_run Symbol.blank ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero)
    Symbol.mark (cfin ++ Symbol.mark :: Rtail)
  have h8 := walkRightToMark_run ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero) cfin
    Symbol.blank Rtail (by decide) h_cfin_mf
  have h9 := wah_stay_run Symbol.blank
    (cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero))
    Symbol.mark Rtail
  have h10 := walkLeftToNonblank_run Rtail (cfin.length + 1) xh
    (xt ++ Symbol.zero :: List.replicate K' Symbol.zero) h_xh_nb
  rw [show List.replicate (cfin.length + 1) Symbol.blank ++ [xh]
        ++ (xt ++ Symbol.zero :: List.replicate K' Symbol.zero)
      = cfin.reverse ++ Symbol.blank :: ((xh :: xt) ++ Symbol.zero :: List.replicate K' Symbol.zero) from by
      rw [← allblank_reverse_snoc cfin h_cfin]; simp [List.append_assoc]] at h10
  have h11 := walkLeftToBlank_run (xt ++ Symbol.zero :: List.replicate K' Symbol.zero)
    (List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) xh h_xh_nb
    (by intro s hs; simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with h | rfl | h
        · exact h_xt_nb s h
        · decide
        · rw [List.eq_of_mem_replicate h]; decide)
  rw [show (xt ++ Symbol.zero :: List.replicate K' Symbol.zero).reverse ++ [xh]
        ++ (List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
      = Symbol.zero :: (List.replicate K' Symbol.zero ++ (xh :: xt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) from by
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc, replicate_append_cons]] at h11
  have h12 := mroNil_run Symbol.zero (List.replicate K' Symbol.zero ++ (xh :: xt).reverse
      ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
  -- ===== c = 0 tail: no-op prepend, then wah blank ; moveRight =====
  -- name the "right" R and its zero-split rs (needs K' ≥ 1)
  have hR : List.replicate K' Symbol.zero ++ (xh :: xt).reverse
        ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail
      = Symbol.zero :: (List.replicate (K' - 1) Symbol.zero ++ (xh :: xt).reverse
          ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail) := by
    obtain ⟨m, rfl⟩ : ∃ m, K' = m + 1 := ⟨K' - 1, by omega⟩
    simp [List.replicate_succ]
  have h13 := prependKZeros_zero_run' ⟨[Symbol.blank], Symbol.zero,
    List.replicate K' Symbol.zero ++ (xh :: xt).reverse
      ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩
  have h14 := wah_stay_run Symbol.blank [Symbol.blank] Symbol.zero
    (List.replicate K' Symbol.zero ++ (xh :: xt).reverse
      ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
  have h15 := mro_run [Symbol.blank] Symbol.blank Symbol.zero
    (List.replicate (K' - 1) Symbol.zero ++ (xh :: xt).reverse
      ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail)
  rw [← hR] at h15
  -- ===== compose inside-out =====
  have hC14 := seq_run_compose (writeAndHalt Symbol.blank Direction.stay) moveRightOnce _ _ _ h14 h15
  have hC13 := seq_run_compose (prependKZeros 0) _ _ _ _ h13 hC14
  have hC12 := seq_run_compose moveRightOnce _ _ _ _ h12 hC13
  have hC11 := seq_run_compose walkLeftToBlank _ _ _ _ h11 hC12
  have hC10 := seq_run_compose walkLeftToNonblank _ _ _ _ h10 hC11
  have hC9 := seq_run_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ h9 hC10
  have hC8 := seq_run_compose walkRightToMark _ _ _ _ h8 hC9
  have hC7 := seq_run_compose (writeAndHalt Symbol.blank Direction.stay) _ _ _ _ h7 hC8
  have hC6 := seq_run_compose walkRightToMark _ _ _ _ h6 hC7
  exact seq_run_compose (writeAndHalt Symbol.zero Direction.stay) _ _ _ _ h5 hC6

/-- **`staticAndCleanup_run` for `c = 0`** (output left `[blank, blank]`). -/
theorem staticAndCleanup_run_zero (cfin xrev : List Symbol)
    (K' : Nat) (hK' : 0 < K') (Rtail : List Symbol)
    (h_cfin_ne : cfin ≠ []) (h_cfin : ∀ s ∈ cfin, s = Symbol.blank)
    (h_xrev_ne : xrev ≠ [])
    (h_xnb : ∀ s ∈ xrev, s ≠ Symbol.blank) (h_xmf : ∀ s ∈ xrev, s ≠ Symbol.mark) :
    ∃ N, steps (staticAndCleanup 0)
        ⟨MachineState.running (staticAndCleanup 0).start,
          ⟨cfin.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate K' Symbol.zero),
            Symbol.mark, Rtail⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
            List.replicate (K' - 1) Symbol.zero ++ xrev.reverse
              ++ List.replicate (cfin.length + 2) Symbol.blank ++ Rtail⟩⟩
    ∧ (∀ i < N, ∃ q, (steps (staticAndCleanup 0)
        ⟨MachineState.running (staticAndCleanup 0).start,
          ⟨cfin.reverse ++ Symbol.mark :: (xrev ++ Symbol.mark :: List.replicate K' Symbol.zero),
            Symbol.mark, Rtail⟩⟩ i).state = MachineState.running q) := by
  obtain ⟨xh, xt, rfl⟩ : ∃ a b, xrev = a :: b := by
    cases xrev with | nil => exact absurd rfl h_xrev_ne | cons a b => exact ⟨a, b, rfl⟩
  have h_xrev_mf : ∀ s ∈ (xh :: xt).reverse, s ≠ Symbol.mark :=
    fun s hs => h_xmf s ((List.mem_reverse).mp hs)
  have h_cfin_mf : ∀ s ∈ cfin, s ≠ Symbol.mark := fun s hs => by rw [h_cfin s hs]; decide
  have hREST2 := rest2_run_zero cfin xt xh K' hK' Rtail h_cfin h_xnb h_xmf
  have hREST1 := mlwtm_prefix_run _ (xh :: xt).reverse (List.replicate K' Symbol.zero)
    (cfin ++ Symbol.mark :: Rtail) _ (by simp) h_xrev_mf hREST2
  rw [List.reverse_reverse] at hREST1
  exact mlwtm_prefix_run _ cfin ((xh :: xt) ++ Symbol.mark :: List.replicate K' Symbol.zero) Rtail _
    h_cfin_ne h_cfin_mf hREST1

/-- **`counterPrependerCore_run` for `c = 0`** (nonempty input). Same as the
    `c ≥ 1` version except the output's LEFT is `[blank, blank]` (the c=0 cleanup
    no-op artefact) instead of `[blank]` — equivalent up to `TapeEquiv`. -/
theorem counterPrependerCore_run_zero (b : Bit) (rest : List Bit) :
    ∃ (N : Nat) (cfin : List Symbol), (∀ s ∈ cfin, s = Symbol.blank) ∧
      steps (counterPrependerCore 0)
          ⟨MachineState.running (counterPrependerCore 0).start, initTape (b :: rest)⟩ N
        = ⟨MachineState.halted HaltState.accept,
            ⟨[Symbol.blank, Symbol.blank], Symbol.zero,
              List.replicate (triNat (((b :: rest).map bitToSymbol).length) - 1) Symbol.zero
                ++ (b :: rest).map bitToSymbol ++ List.replicate (cfin.length + 2) Symbol.blank⟩⟩
      ∧ (∀ i < N, ∃ q, (steps (counterPrependerCore 0)
          ⟨MachineState.running (counterPrependerCore 0).start, initTape (b :: rest)⟩ i).state
          = MachineState.running q) := by
  obtain ⟨y, yt, hys⟩ : ∃ y yt, ((b :: rest).map bitToSymbol).reverse = y :: yt := by
    cases h : ((b :: rest).map bitToSymbol).reverse with
    | nil => exact absurd h (by simp)
    | cons y yt => exact ⟨y, yt, rfl⟩
  obtain ⟨_, h_ys_nb, h_ys_mf⟩ := ys_props b rest
  rw [hys] at h_ys_nb h_ys_mf
  have h_ys_ne : (y :: yt) ≠ [] := by simp
  have hgaps_blank : ∀ g ∈ cpcGaps yt.length 0, ∀ s ∈ g, s = Symbol.blank := by
    intro g hg s hs
    rw [cpcGaps] at hg; simp only [List.mem_append] at hg
    rcases hg with hb | he
    · rw [List.eq_of_mem_replicate hb] at hs; simpa using hs
    · rw [List.eq_of_mem_replicate he] at hs; simp at hs
  have hKlen : (cpcGaps yt.length 0).length + 1 = ((b :: rest).map bitToSymbol).length + 0 := by
    have hl : ((b :: rest).map bitToSymbol).length = yt.length + 1 := by
      rw [← List.length_reverse, hys]; simp
    rw [cpcGaps]; simp only [List.length_append, List.length_replicate]; omega
  have hxs : (y :: yt).reverse = (b :: rest).map bitToSymbol := by rw [← hys, List.reverse_reverse]
  have hCeq : Symbol.blank :: Symbol.one :: counterTail (cpcGaps yt.length 0) []
      = gapPat (yt.length + 1) ++ List.replicate 0 Symbol.one := by
    rw [counterTail_cpcGaps, gapPat_cons]; rfl
  have hKpos : 0 < triNat (((b :: rest).map bitToSymbol).length + 0) := by
    have hl : ((b :: rest).map bitToSymbol).length = yt.length + 1 := by
      rw [← List.length_reverse, hys]; simp
    rw [hl]
    show 0 < triNat (yt.length + 1 + 0)
    have : triNat (yt.length + 1 + 0) = triNat (yt.length + 0) + (yt.length + 0 + 1) := rfl
    omega
  obtain ⟨Mol, cfin, h_cfin_blank, h_cfin_ne, hOLcfg, hOLrun⟩ :=
    outerLoop_run (cpcGaps yt.length 0) [] (y :: yt) [] 0 []
      (by intro s hs; simp at hs) hgaps_blank (by intro s hs; simp at hs) h_ys_ne h_ys_mf
  have hStatic := staticAndCleanup_run_zero cfin (y :: yt)
    (triNat (((b :: rest).map bitToSymbol).length + 0)) hKpos []
    h_cfin_ne h_cfin_blank h_ys_ne h_ys_nb h_ys_mf
  rw [hxs, List.append_nil] at hStatic
  have h1 : ∃ N, steps outerLoop
      ⟨MachineState.running outerBody.start,
        ⟨(Symbol.blank :: ([] : List Symbol)).reverse ++ Symbol.mark
          :: ((y :: yt) ++ Symbol.mark :: List.replicate 0 Symbol.zero),
          Symbol.one, counterTail (cpcGaps yt.length 0) [] ++ Symbol.mark :: []⟩⟩ N
      = ⟨MachineState.halted HaltState.accept,
          ⟨cfin.reverse ++ Symbol.mark :: ((y :: yt) ++ Symbol.mark
            :: List.replicate (triNat (((b :: rest).map bitToSymbol).length + 0)) Symbol.zero),
            Symbol.mark, []⟩⟩
      ∧ (∀ i < N, ∃ q, (steps outerLoop
        ⟨MachineState.running outerBody.start,
          ⟨(Symbol.blank :: ([] : List Symbol)).reverse ++ Symbol.mark
            :: ((y :: yt) ++ Symbol.mark :: List.replicate 0 Symbol.zero),
            Symbol.one, counterTail (cpcGaps yt.length 0) [] ++ Symbol.mark :: []⟩⟩ i).state
        = MachineState.running q) := by
    refine ⟨Mol, ?_, hOLrun⟩
    rw [hOLcfg, Nat.zero_add, hKlen]
  have hC := seq_run_compose outerLoop (staticAndCleanup 0) _ _ _ h1 hStatic
  have hWRTO := walkRightToOne_run [] (Symbol.mark :: ((y :: yt) ++ [Symbol.mark])) Symbol.blank
    Symbol.one (counterTail (cpcGaps yt.length 0) [] ++ [Symbol.mark]) (Or.inl rfl)
    (by intro s hs; simp at hs) (Or.inl rfl)
  have hWRTO_C := seq_run_compose walkRightToOne (seq outerLoop (staticAndCleanup 0)) _ _ _ hWRTO hC
  have h_C_mf : ∀ s ∈ Symbol.blank :: (Symbol.one :: counterTail (cpcGaps yt.length 0) []), s ≠ Symbol.mark := by
    intro s hs
    rw [hCeq] at hs
    simp only [List.mem_append] at hs
    rcases hs with hg | ho
    · have : ∀ k, ∀ t ∈ gapPat k, t = Symbol.blank ∨ t = Symbol.one := by
        intro k; induction k with
        | zero => intro t ht; simp [gapPat] at ht
        | succ k ih => intro t ht; rw [gapPat_cons] at ht
                       rcases List.mem_cons.mp ht with rfl | ht2
                       · exact Or.inl rfl
                       · rcases List.mem_cons.mp ht2 with rfl | ht3
                         · exact Or.inr rfl
                         · exact ih t ht3
      rcases this _ s hg with h | h <;> rw [h] <;> decide
    · rw [List.eq_of_mem_replicate ho]; decide
  have hNav := nav_prefix_run (seq walkRightToOne (seq outerLoop (staticAndCleanup 0)))
    Symbol.blank (Symbol.one :: counterTail (cpcGaps yt.length 0) [])
    ((y :: yt) ++ [Symbol.mark]) [] _ h_C_mf hWRTO_C
  rw [show (Symbol.blank :: (Symbol.one :: counterTail (cpcGaps yt.length 0) [])).reverse
        ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark])
      = List.replicate 0 Symbol.one ++ (gapPat (y :: yt).length).reverse
          ++ Symbol.mark :: ((y :: yt) ++ [Symbol.mark]) from by
      rw [show Symbol.blank :: (Symbol.one :: counterTail (cpcGaps yt.length 0) [])
            = gapPat (yt.length + 1) ++ List.replicate 0 Symbol.one from hCeq]
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc]] at hNav
  have hSeed := seedC_run 0 (y :: yt) yt.length
  have hSeedNav := seq_run_compose (seedC 0)
    (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq walkRightToOne (seq outerLoop (staticAndCleanup 0)))))) _ _ _ hSeed hNav
  have hPhase := phase3b1_run b rest
  rw [hys] at hPhase
  obtain ⟨P, hPhalt, hPrun⟩ := seq_run_compose phase3b1
    (seq (seedC 0) (seq moveLeftOnce (seq walkLeftToMark (seq moveRightOnce
      (seq walkRightToOne (seq outerLoop (staticAndCleanup 0))))))) _ _ _ hPhase hSeedNav
  exact ⟨P, cfin, h_cfin_blank, hPhalt, hPrun⟩

end PNP.TM
