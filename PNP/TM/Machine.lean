import PNP.TM.Tape

/-!
# Turing Machines

A deterministic Turing machine is a finite-state device that reads and writes
symbols on a tape and moves a read head left, right, or stays in place. We
parameterize the machine by the number `n` of *running* states; halting is
modeled by separate `accept`/`reject` states outside the `Fin n` index.

## Design Notes
- `Fin n` indexes the running states; the start state is some `Fin n`.
- Halting is explicit: there is no implicit "no transition" halt — every
  running state has a defined transition for every symbol.
- A `Transition` packages the three things a step decides: next state,
  symbol to write, and direction to move.
-/

namespace PNP.TM

-- ============================================================================
-- Section 1: Direction
-- ============================================================================

/-- Direction of head movement after a transition. -/
inductive Direction where
  | left  : Direction
  | right : Direction
  | stay  : Direction
  deriving DecidableEq, Repr

-- ============================================================================
-- Section 2: Machine States (Running and Halted)
-- ============================================================================

/-- The two possible terminal states. -/
inductive HaltState where
  | accept : HaltState
  | reject : HaltState
  deriving DecidableEq, Repr

/-- The overall state of a machine with `n` running states:
    either currently `running` at some `Fin n`, or `halted` in
    accept/reject. -/
inductive MachineState (n : Nat) where
  | running : Fin n → MachineState n
  | halted  : HaltState → MachineState n
  deriving Repr

namespace MachineState

/-- A state is halted iff it has the `halted` form. -/
def isHalted : MachineState n → Bool
  | running _ => false
  | halted  _ => true

/-- An accepting halt state. -/
def isAccept : MachineState n → Bool
  | halted HaltState.accept => true
  | _                       => false

/-- A rejecting halt state. -/
def isReject : MachineState n → Bool
  | halted HaltState.reject => true
  | _                       => false

end MachineState

-- ============================================================================
-- Section 3: Transitions and the Machine Itself
-- ============================================================================

/-- A single transition's three outputs: the next machine state,
    the symbol to write, and the direction to move. -/
structure Transition (n : Nat) where
  nextState : MachineState n
  write     : Symbol
  move      : Direction
  deriving Repr

/-- A deterministic Turing machine with `n` running states.

    `transition q s` is the action taken when running in state `q`
    reading symbol `s`. `start` is the initial running state. -/
structure TM (n : Nat) where
  transition : Fin n → Symbol → Transition n
  start      : Fin n

end PNP.TM
