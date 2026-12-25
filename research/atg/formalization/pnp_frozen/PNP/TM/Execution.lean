import PNP.TM.Machine
import PNP.Strings

/-!
# Turing Machine Execution

A *configuration* is a snapshot of a running TM: its current state plus
its tape. The semantics of a TM is given by `step`, which advances a
configuration by one transition. Multi-step execution `steps tm c k`
iterates `step` exactly `k` times.

A machine *accepts* an input if some prefix of its execution reaches an
accepting halt state; it *rejects* if it reaches a rejecting halt state;
it *halts* if either occurs.

## Conventions
- Each step writes first, then moves.
- Halted configurations are idempotent under `step` — once halted, stays halted.
- `initConfig` places the input on the tape starting at the head, with
  blanks to the left and beyond the input on the right.
-/

namespace PNP.TM

open PNP.Strings

-- ============================================================================
-- Section 1: Configurations and Initialization
-- ============================================================================

/-- A configuration: the state of the machine plus the state of the tape. -/
structure Config (n : Nat) where
  state : MachineState n
  tape  : Tape
  deriving Repr

/-- Convert an input bit to a tape symbol. -/
def bitToSymbol : Bit → Symbol
  | false => Symbol.zero
  | true  => Symbol.one

/-- Place the input on a fresh tape with the head over the first symbol
    (or `blank` if the input is empty). -/
def initTape : BitString → Tape
  | []     => ⟨[], Symbol.blank, []⟩
  | b :: r => ⟨[], bitToSymbol b, r.map bitToSymbol⟩

/-- The starting configuration of `tm` on `input`. -/
def initConfig (tm : TM n) (input : BitString) : Config n :=
  { state := MachineState.running tm.start, tape := initTape input }

-- ============================================================================
-- Section 2: Single-Step Semantics
-- ============================================================================

/-- Apply a `Direction` to a tape after the write. -/
def applyMove (t : Tape) : Direction → Tape
  | Direction.left  => t.moveLeft
  | Direction.right => t.moveRight
  | Direction.stay  => t

/-- Advance the configuration one step.
    Halted configurations are fixed points. -/
def step (tm : TM n) (c : Config n) : Config n :=
  match c.state with
  | MachineState.halted _   => c
  | MachineState.running q  =>
      let tr      := tm.transition q c.tape.read
      let written := c.tape.write tr.write
      { state := tr.nextState, tape := applyMove written tr.move }

-- ============================================================================
-- Section 3: Multi-Step Semantics
-- ============================================================================

/-- Iterate `step` `k` times. -/
def steps (tm : TM n) (c : Config n) : Nat → Config n
  | 0     => c
  | k + 1 => step tm (steps tm c k)

@[simp] theorem steps_zero (tm : TM n) (c : Config n) :
    steps tm c 0 = c := rfl

@[simp] theorem steps_succ (tm : TM n) (c : Config n) (k : Nat) :
    steps tm c (k + 1) = step tm (steps tm c k) := rfl

/-- Composing step counts: `j + k` steps = `j` steps then `k` more. -/
theorem steps_add (tm : TM n) (c : Config n) (j k : Nat) :
    steps tm c (j + k) = steps tm (steps tm c j) k := by
  induction k with
  | zero =>
      show steps tm c (j + 0) = steps tm (steps tm c j) 0
      rw [Nat.add_zero]
      rfl
  | succ k ih =>
      show steps tm c (j + (k + 1)) = step tm (steps tm (steps tm c j) k)
      rw [← Nat.add_assoc]
      show step tm (steps tm c (j + k)) = step tm (steps tm (steps tm c j) k)
      rw [ih]

-- ============================================================================
-- Section 4: Halting, Acceptance, Rejection
-- ============================================================================

/-- A configuration is halted iff its state is a halt state. -/
def Config.IsHalted (c : Config n) : Prop :=
  ∃ h : HaltState, c.state = MachineState.halted h

/-- `tm` halts on `input` within `k` steps. -/
def haltsIn (tm : TM n) (input : BitString) (k : Nat) : Prop :=
  Config.IsHalted (steps tm (initConfig tm input) k)

/-- `tm` halts on `input` (for some step count). -/
def halts (tm : TM n) (input : BitString) : Prop :=
  ∃ k, haltsIn tm input k

/-- `tm` accepts `input` if some prefix of its run reaches an accepting halt. -/
def accepts (tm : TM n) (input : BitString) : Prop :=
  ∃ k, (steps tm (initConfig tm input) k).state = MachineState.halted HaltState.accept

/-- `tm` rejects `input` if some prefix of its run reaches a rejecting halt. -/
def rejects (tm : TM n) (input : BitString) : Prop :=
  ∃ k, (steps tm (initConfig tm input) k).state = MachineState.halted HaltState.reject

/-- **Step-bounded acceptance.** `acceptsIn tm input k` says `tm` reaches an
    accepting halt on `input` within `k` steps (i.e., at some `j ≤ k`).

    This is the atomic step-count predicate: the polynomial bound used in
    `polyBoundedAccepts` is exactly `acceptsIn` with `k = eval p |input|`.
    Factoring it out lets the s-m-n / Kleene infrastructure state step-count
    claims without depending on `Polynomial`. -/
def acceptsIn (tm : TM n) (input : BitString) (k : Nat) : Prop :=
  ∃ j ≤ k, (steps tm (initConfig tm input) j).state =
    MachineState.halted HaltState.accept

/-- **Acceptance from an arbitrary configuration.** `acceptsFromConfig tm c`
    says some prefix of `tm`'s run *starting from `c`* reaches an accepting
    halt. Generalizes `accepts` (which is `acceptsFromConfig tm (initConfig tm x)`).

    Needed by the combinator library: `seq M₁ M₂` requires reasoning about
    `M₂`'s behavior starting from the tape `M₁` leaves behind, which is
    in general NOT `initConfig M₂ _`. Phrasing on `Config` rather than
    `BitString` avoids round-tripping the Huet-zipper tape through
    `initTape`. -/
def acceptsFromConfig (tm : TM n) (c : Config n) : Prop :=
  ∃ k, (steps tm c k).state = MachineState.halted HaltState.accept

/-- **Step-bounded `acceptsFromConfig`.** -/
def acceptsFromConfigIn (tm : TM n) (c : Config n) (k : Nat) : Prop :=
  ∃ j ≤ k, (steps tm c j).state = MachineState.halted HaltState.accept

/-- `accepts` is `acceptsFromConfig` at the initial configuration. -/
theorem accepts_iff_acceptsFromConfig {tm : TM n} {input : BitString} :
    accepts tm input ↔ acceptsFromConfig tm (initConfig tm input) := Iff.rfl

/-- `acceptsIn` is `acceptsFromConfigIn` at the initial configuration. -/
theorem acceptsIn_iff_acceptsFromConfigIn {tm : TM n} {input : BitString} {k : Nat} :
    acceptsIn tm input k ↔ acceptsFromConfigIn tm (initConfig tm input) k := Iff.rfl

-- ============================================================================
-- Section 5: Basic Properties
-- ============================================================================

/-- Once halted, a configuration stays halted under `step`. -/
theorem halted_stays {tm : TM n} {c : Config n} (h : c.IsHalted) : step tm c = c := by
  obtain ⟨hs, heq⟩ := h
  unfold step
  rw [heq]

/-- Accepting implies halting. -/
theorem accepts_halts {tm : TM n} {input : BitString} :
    accepts tm input → halts tm input := by
  intro ⟨k, hk⟩
  exact ⟨k, HaltState.accept, hk⟩

/-- Rejecting implies halting. -/
theorem rejects_halts {tm : TM n} {input : BitString} :
    rejects tm input → halts tm input := by
  intro ⟨k, hk⟩
  exact ⟨k, HaltState.reject, hk⟩

-- ============================================================================
-- Section 6: Step-Bounded Acceptance — Basic Lemmas
-- ============================================================================

/-- Monotonicity: enlarging the step bound preserves `acceptsIn`. -/
theorem acceptsIn_mono {tm : TM n} {input : BitString} {j k : Nat}
    (hle : j ≤ k) : acceptsIn tm input j → acceptsIn tm input k := by
  intro ⟨i, hi_le, hi⟩
  exact ⟨i, Nat.le_trans hi_le hle, hi⟩

/-- Step-bounded acceptance implies unbounded acceptance. -/
theorem acceptsIn_implies_accepts {tm : TM n} {input : BitString} {k : Nat} :
    acceptsIn tm input k → accepts tm input := by
  intro ⟨j, _, hj⟩
  exact ⟨j, hj⟩

end PNP.TM
