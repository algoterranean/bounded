import PNP.TM.Execution
import PNP.Problems

/-!
# Decidability and Recognizability

A TM *decides* a language if it halts on every input and accepts exactly
the inputs in the language. A TM *recognizes* a language if it accepts
exactly the inputs in the language (with no halting guarantee on rejections).

Recognizable ⊇ Decidable. Decidable languages are closed under complement;
the construction swaps every `halted accept` transition with `halted reject`.
The two machines execute in lockstep — same tape, same running-state
trajectory — and diverge only in which halt state they enter.
-/

namespace PNP.TM

open PNP.Strings PNP.Problems

-- ============================================================================
-- Section 1: Definitions
-- ============================================================================

/-- `tm` decides `L`: halts on every input and accepts iff the input is in `L`. -/
def decides (tm : TM n) (L : Language) : Prop :=
  ∀ input, halts tm input ∧ (accepts tm input ↔ L input)

/-- `tm` recognizes `L`: accepts iff the input is in `L`.
    No halting requirement on inputs outside `L`. -/
def recognizes (tm : TM n) (L : Language) : Prop :=
  ∀ input, accepts tm input ↔ L input

/-- A language is *decidable* if some TM decides it. -/
def Decidable' (L : Language) : Prop := ∃ n, ∃ tm : TM n, decides tm L

/-- A language is *recognizable* (semi-decidable) if some TM recognizes it. -/
def Recognizable (L : Language) : Prop := ∃ n, ∃ tm : TM n, recognizes tm L

-- ============================================================================
-- Section 2: Decidable ⊆ Recognizable
-- ============================================================================

theorem decidable_implies_recognizable {L : Language} :
    Decidable' L → Recognizable L := by
  intro ⟨n, tm, hdec⟩
  exact ⟨n, tm, fun input => (hdec input).2⟩

-- ============================================================================
-- Section 3: The Halt-State Swap Construction
-- ============================================================================

/-- Swap accept and reject. -/
def swapHaltState : HaltState → HaltState
  | HaltState.accept => HaltState.reject
  | HaltState.reject => HaltState.accept

/-- Swap halt states inside a `MachineState`; running states are unchanged. -/
def swapMachineState : MachineState n → MachineState n
  | MachineState.running q => MachineState.running q
  | MachineState.halted  h => MachineState.halted (swapHaltState h)

/-- Apply the swap inside a transition's `nextState`. -/
def swapTransition (tr : Transition n) : Transition n :=
  { tr with nextState := swapMachineState tr.nextState }

/-- The TM whose transitions have all halt destinations swapped. -/
def TM.swapHalt (tm : TM n) : TM n :=
  { tm with transition := fun q s => swapTransition (tm.transition q s) }

-- ============================================================================
-- Section 4: Swap Lemmas
-- ============================================================================

@[simp] theorem swapHaltState_accept :
    swapHaltState HaltState.accept = HaltState.reject := rfl

@[simp] theorem swapHaltState_reject :
    swapHaltState HaltState.reject = HaltState.accept := rfl

@[simp] theorem swapMachineState_running (q : Fin n) :
    swapMachineState (MachineState.running q) = MachineState.running q := rfl

@[simp] theorem swapMachineState_halted (h : HaltState) :
    swapMachineState (MachineState.halted h : MachineState n) =
      MachineState.halted (swapHaltState h) := rfl

@[simp] theorem swapHaltState_involution (h : HaltState) :
    swapHaltState (swapHaltState h) = h := by cases h <;> rfl

@[simp] theorem swapMachineState_involution (s : MachineState n) :
    swapMachineState (swapMachineState s) = s := by
  cases s with
  | running _ => rfl
  | halted h  => simp

@[simp] theorem swapHalt_start (tm : TM n) : (TM.swapHalt tm).start = tm.start := rfl

theorem initConfig_swapHalt (tm : TM n) (input : BitString) :
    initConfig (TM.swapHalt tm) input = initConfig tm input := rfl

-- ============================================================================
-- Section 5: Once Halted, Stays Halted (in the Same Halt State)
-- ============================================================================

/-- If a configuration reaches a halt state at step `i`, it stays there
    for all subsequent steps. -/
theorem stays_halted {tm : TM n} {c : Config n} {h : HaltState}
    (hh : c.state = MachineState.halted h) :
    ∀ d, (steps tm c d).state = MachineState.halted h
  | 0     => hh
  | d + 1 => by
      show (step tm (steps tm c d)).state = MachineState.halted h
      rw [halted_stays ⟨h, stays_halted hh d⟩]
      exact stays_halted hh d

/-- A deterministic TM cannot both accept and reject the same input. -/
theorem not_accept_and_reject (tm : TM n) (input : BitString) (j k : Nat)
    (ha : (steps tm (initConfig tm input) j).state = MachineState.halted HaltState.accept)
    (hr : (steps tm (initConfig tm input) k).state = MachineState.halted HaltState.reject) :
    False := by
  -- Both runs reach a halt state; stays_halted plus steps_add says
  -- both paths agree at j + k, contradicting different halt states.
  have h1 : (steps tm (initConfig tm input) (j + k)).state = MachineState.halted HaltState.accept := by
    rw [steps_add]
    exact stays_halted ha k
  have h2 : (steps tm (initConfig tm input) (k + j)).state = MachineState.halted HaltState.reject := by
    rw [steps_add]
    exact stays_halted hr j
  rw [Nat.add_comm k j] at h2
  rw [h1] at h2
  cases h2

-- ============================================================================
-- Section 6: Lockstep Execution
-- ============================================================================

/-- Single-step lockstep: equal tapes and swap-related states are preserved. -/
theorem step_swap_invariant {tm : TM n} {c₁ c₂ : Config n}
    (htape : c₁.tape = c₂.tape)
    (hstate : c₁.state = swapMachineState c₂.state) :
    (step (TM.swapHalt tm) c₁).tape = (step tm c₂).tape ∧
    (step (TM.swapHalt tm) c₁).state = swapMachineState (step tm c₂).state := by
  cases hcase : c₂.state with
  | running q =>
      have h1 : c₁.state = MachineState.running q := by
        rw [hstate, hcase]; rfl
      unfold step TM.swapHalt swapTransition
      rw [hcase, h1, htape]
      exact ⟨rfl, rfl⟩
  | halted hh =>
      have h1 : c₁.state = MachineState.halted (swapHaltState hh) := by
        rw [hstate, hcase]; rfl
      unfold step
      rw [hcase, h1]
      refine ⟨htape, ?_⟩
      rw [hstate, hcase]

/-- Multi-step lockstep. -/
theorem steps_swap_invariant (tm : TM n) :
    ∀ (k : Nat) (c₁ c₂ : Config n),
      c₁.tape = c₂.tape →
      c₁.state = swapMachineState c₂.state →
      (steps (TM.swapHalt tm) c₁ k).tape = (steps tm c₂ k).tape ∧
      (steps (TM.swapHalt tm) c₁ k).state = swapMachineState (steps tm c₂ k).state
  | 0,     _,  _,  htape, hstate => ⟨htape, hstate⟩
  | k + 1, c₁, c₂, htape, hstate => by
      have ih := steps_swap_invariant tm k c₁ c₂ htape hstate
      exact step_swap_invariant ih.1 ih.2

/-- The initial config is fixed by `swapMachineState` (state is `running`). -/
theorem initConfig_state_swap (tm : TM n) (input : BitString) :
    (initConfig tm input).state = swapMachineState (initConfig tm input).state := by
  unfold initConfig
  rfl

-- ============================================================================
-- Section 7: Acceptance/Rejection Under the Swap
-- ============================================================================

/-- `swapHalt tm` accepts iff `tm` rejects. -/
theorem swapHalt_accepts_iff_rejects (tm : TM n) (input : BitString) :
    accepts (TM.swapHalt tm) input ↔ rejects tm input := by
  constructor
  · intro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [initConfig_swapHalt] at hk
    have hinv := (steps_swap_invariant tm k (initConfig tm input) (initConfig tm input)
                    rfl (initConfig_state_swap tm input)).2
    rw [hk] at hinv
    -- hinv : halted accept = swapMachineState (steps tm ... k).state
    -- Apply swap to both sides; involution yields the state directly.
    have h := congrArg swapMachineState hinv
    simp only [swapMachineState_involution, swapMachineState_halted,
               swapHaltState_accept] at h
    exact h.symm
  · intro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [initConfig_swapHalt]
    have hinv := (steps_swap_invariant tm k (initConfig tm input) (initConfig tm input)
                    rfl (initConfig_state_swap tm input)).2
    rw [hk] at hinv
    -- hinv : (steps swapHalt ... k).state = swapMachineState (halted reject) = halted accept
    simp only [swapMachineState_halted, swapHaltState_reject] at hinv
    exact hinv

/-- If `tm` halts on `input`, so does `swapHalt tm`. -/
theorem swapHalt_halts {tm : TM n} {input : BitString}
    (h : halts tm input) : halts (TM.swapHalt tm) input := by
  obtain ⟨k, hh, hk⟩ := h
  refine ⟨k, swapHaltState hh, ?_⟩
  rw [initConfig_swapHalt]
  have hinv := (steps_swap_invariant tm k (initConfig tm input) (initConfig tm input)
                  rfl (initConfig_state_swap tm input)).2
  rw [hk] at hinv
  exact hinv

-- ============================================================================
-- Section 8: Closure Under Complement
-- ============================================================================

/-- Decidable languages are closed under complement. -/
theorem decidable_complement {L : Language} :
    Decidable' L → Decidable' (compl L) := by
  intro ⟨n, tm, hdec⟩
  refine ⟨n, TM.swapHalt tm, ?_⟩
  intro input
  obtain ⟨hhalt, haccept⟩ := hdec input
  refine ⟨swapHalt_halts hhalt, ?_⟩
  rw [swapHalt_accepts_iff_rejects]
  -- Goal: rejects tm input ↔ compl L input  (i.e., ¬ L input)
  constructor
  · intro ⟨k, hreject⟩ hL
    obtain ⟨k', haccept'⟩ := haccept.mpr hL
    exact not_accept_and_reject tm input k' k haccept' hreject
  · intro hnL
    obtain ⟨k, hh, hk⟩ := hhalt
    cases hh with
    | accept => exact absurd (haccept.mp ⟨k, hk⟩) hnL
    | reject => exact ⟨k, hk⟩

end PNP.TM
