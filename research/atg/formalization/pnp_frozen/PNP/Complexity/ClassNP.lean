import PNP.TM.Execution
import PNP.Complexity.ClassP

/-!
# The Complexity Class NP (Nondeterministic Definition)

An `NTM` is like a deterministic TM, except the transition function gives
a *set* of allowed transitions for each (state, symbol) pair, not just one.
An NTM *accepts* an input if SOME computation path reaches an accepting
halt state. `NP` is the class of languages with polynomial-time NTM
recognizers.

The verifier-based equivalent definition lives in `Verifier.lean`; their
equivalence is the content of `NPEquivalence.lean`.

## Design

- `NTM.transition q s tr` is a `Prop` saying "`tr` is a valid choice when
  state-symbol is (q, s)". This is just `Set (Transition n)` curried.
- `stepRel` is the one-step nondeterministic relation between configurations.
  Once halted, a configuration stays put (deterministic in the halt cases).
- `reachIn ntm c c' k` says `c'` is reachable from `c` in exactly `k`
  nondeterministic steps.
- `nPolyTime` says: every accepted input has *some* accepting path of
  polynomial length. (Other paths may diverge — only the existence of a
  short accepting witness matters.)
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

-- ============================================================================
-- Section 1: Nondeterministic TMs
-- ============================================================================

/-- A nondeterministic TM with `n` running states.
    `transition q s tr` says `tr` is one of the (possibly many) allowed
    actions when reading `s` in state `q`. -/
structure NTM (n : Nat) where
  transition : Fin n → Symbol → Transition n → Prop
  start      : Fin n

namespace NTM

/-- The initial NTM configuration for an input — same shape as TM's. -/
def initConfig (ntm : NTM n) (input : BitString) : Config n :=
  { state := MachineState.running ntm.start, tape := initTape input }

/-- One-step nondeterministic transition relation. -/
def stepRel (ntm : NTM n) (c c' : Config n) : Prop :=
  match c.state with
  | MachineState.halted _   => c' = c
  | MachineState.running q  =>
      ∃ tr, ntm.transition q c.tape.read tr ∧
            c' = { state := tr.nextState,
                   tape  := applyMove (c.tape.write tr.write) tr.move }

/-- `c'` is reachable from `c` in exactly `k` nondeterministic steps. -/
def reachIn (ntm : NTM n) : Config n → Config n → Nat → Prop
  | c, c', 0     => c' = c
  | c, c', k + 1 => ∃ c'', reachIn ntm c c'' k ∧ stepRel ntm c'' c'

end NTM

-- ============================================================================
-- Section 2: Acceptance, Time, and NP
-- ============================================================================

/-- An NTM accepts an input if some path reaches an accepting halt state. -/
def nAccepts (ntm : NTM n) (input : BitString) : Prop :=
  ∃ k c, NTM.reachIn ntm (NTM.initConfig ntm input) c k ∧
         c.state = MachineState.halted HaltState.accept

/-- An NTM runs in polynomial time if every accepted input has some
    accepting path of polynomial length. -/
def nPolyTime (ntm : NTM n) : Prop :=
  ∃ p : Polynomial,
    ∀ input, nAccepts ntm input →
      ∃ k c, NTM.reachIn ntm (NTM.initConfig ntm input) c k ∧
             c.state = MachineState.halted HaltState.accept ∧
             k ≤ Polynomial.eval p input.length

/-- A language is in `NP` if some polynomial-time NTM recognizes it. -/
def inNP (L : Language) : Prop :=
  ∃ n, ∃ ntm : NTM n,
    (∀ input, nAccepts ntm input ↔ L input) ∧
    nPolyTime ntm

-- ============================================================================
-- Section 3: Deterministic TMs Lift to NTMs
-- ============================================================================

/-- A deterministic TM is the special case of an NTM whose transition
    relation is a (functional) singleton at each (state, symbol). -/
def TM.toNTM (tm : TM n) : NTM n where
  transition := fun q s tr => tr = tm.transition q s
  start      := tm.start

-- ============================================================================
-- Section 4: Reaching in the Lifted NTM Matches Deterministic Stepping
-- ============================================================================

/-- The deterministic step is the unique successor under the lifted NTM. -/
private theorem stepRel_toNTM (tm : TM n) (c c' : Config n) :
    NTM.stepRel (TM.toNTM tm) c c' ↔ c' = step tm c := by
  unfold NTM.stepRel step TM.toNTM
  cases c.state with
  | halted _  =>
      constructor
      · intro h; exact h
      · intro h; exact h
  | running q =>
      constructor
      · intro ⟨tr, htr, hc'⟩
        rw [htr] at hc'
        exact hc'
      · intro hc'
        exact ⟨tm.transition q c.tape.read, rfl, hc'⟩

/-- Reaching in the lifted NTM matches deterministic multi-step execution. -/
theorem reachIn_toNTM (tm : TM n) (c c' : Config n) :
    ∀ k, NTM.reachIn (TM.toNTM tm) c c' k ↔ c' = steps tm c k
  | 0 => by
      show c' = c ↔ c' = c
      exact Iff.rfl
  | k + 1 => by
      show (∃ c'', NTM.reachIn (TM.toNTM tm) c c'' k ∧ NTM.stepRel (TM.toNTM tm) c'' c')
           ↔ c' = step tm (steps tm c k)
      constructor
      · intro ⟨c'', hreach, hstep⟩
        rw [(reachIn_toNTM tm c c'' k).mp hreach] at hstep
        exact (stepRel_toNTM tm _ _).mp hstep
      · intro hc'
        refine ⟨steps tm c k, ?_, ?_⟩
        · exact (reachIn_toNTM tm c _ k).mpr rfl
        · exact (stepRel_toNTM tm _ _).mpr hc'

-- ============================================================================
-- Section 5: P ⊆ NP
-- ============================================================================

/-- Every language in P is in NP. -/
theorem p_subset_np {L : Language} (h : inP L) : inNP L := by
  obtain ⟨n, tm, hdec, hpoly⟩ := h
  refine ⟨n, TM.toNTM tm, ?_, ?_⟩
  · -- nAccepts (toNTM tm) input ↔ L input
    intro input
    constructor
    · intro ⟨k, c, hreach, haccept⟩
      have := (reachIn_toNTM tm _ _ k).mp hreach
      subst this
      exact (hdec input).2.mp ⟨k, haccept⟩
    · intro hL
      obtain ⟨k, hk⟩ := (hdec input).2.mpr hL
      refine ⟨k, steps tm (initConfig tm input) k, ?_, hk⟩
      exact (reachIn_toNTM tm _ _ k).mpr rfl
  · -- nPolyTime (toNTM tm)
    obtain ⟨p, htime⟩ := hpoly
    refine ⟨p, ?_⟩
    intro input hnacc
    -- Extract the deterministic accept step from the NTM acceptance witness.
    have hacc : accepts tm input := by
      obtain ⟨k, c, hreach, hk⟩ := hnacc
      have := (reachIn_toNTM tm _ _ k).mp hreach
      subst this
      exact ⟨k, hk⟩
    obtain ⟨j, hj⟩ := hacc
    obtain ⟨hh, hhalt⟩ := htime input
    -- We'll witness the accepting path with k = eval p input.length steps:
    refine ⟨Polynomial.eval p input.length,
            steps tm (initConfig tm input) (Polynomial.eval p input.length),
            (reachIn_toNTM tm _ _ _).mpr rfl, ?_, Nat.le_refl _⟩
    -- We need (steps tm initial (eval p length)).state = halted accept.
    -- We know it's `halted hh` (from htime). Show hh = accept using
    -- stays_halted at j + (eval p length) from both sides.
    have key1 : (steps tm (initConfig tm input)
                 (j + Polynomial.eval p input.length)).state
                = MachineState.halted HaltState.accept := by
      rw [steps_add]; exact stays_halted hj _
    have key2 : (steps tm (initConfig tm input)
                 (Polynomial.eval p input.length + j)).state
                = MachineState.halted hh := by
      rw [steps_add]; exact stays_halted hhalt _
    rw [Nat.add_comm] at key2
    rw [key1] at key2
    -- key2 : halted accept = halted hh
    cases hh with
    | accept => exact hhalt
    | reject => cases key2

end PNP.Complexity
