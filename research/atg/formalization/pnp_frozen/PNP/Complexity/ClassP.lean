import PNP.Problems
import PNP.TM.Decidability
import PNP.Complexity.TimeComplexity

/-!
# The Complexity Class P

`P` is the class of languages decidable in deterministic polynomial time.

## Closures
- Under complement: provable via the `swapHalt` construction from
  `TM.Decidability`. The swapped TM has the *same* transition table
  structure (only the labels on halt states change), so its running
  time is identical step-for-step.
- Under union and intersection: standard textbook constructions require
  composing two TMs (run M₁, then run M₂ on the same input). Formalizing
  this requires a sequential-composition combinator on TMs that we have
  not built; we sketch the construction in comments but leave the
  theorems out of this file. They can be added once the combinator exists.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

-- ============================================================================
-- Section 1: Definition of P
-- ============================================================================

/-- A language is in `P` if some TM decides it in polynomial time. -/
def inP (L : Language) : Prop :=
  ∃ n, ∃ tm : TM n, decides tm L ∧ polyTime tm

-- ============================================================================
-- Section 2: Step-Preserving Swap
-- ============================================================================

/-- `swapHalt` preserves the exact halting step count. -/
theorem swapHalt_haltsIn (tm : TM n) (input : BitString) (k : Nat) :
    haltsIn tm input k → haltsIn (TM.swapHalt tm) input k := by
  intro ⟨hh, hk⟩
  refine ⟨swapHaltState hh, ?_⟩
  rw [initConfig_swapHalt]
  have hinv := (steps_swap_invariant tm k
                  (initConfig tm input) (initConfig tm input)
                  rfl (initConfig_state_swap tm input)).2
  rw [hk] at hinv
  exact hinv

/-- `swapHalt` preserves polynomial running time. -/
theorem swapHalt_polyTime {tm : TM n} (h : polyTime tm) :
    polyTime (TM.swapHalt tm) := by
  obtain ⟨p, htime⟩ := h
  refine ⟨p, ?_⟩
  intro input
  exact swapHalt_haltsIn tm input _ (htime input)

-- ============================================================================
-- Section 3: Closure Under Complement
-- ============================================================================

/-- P is closed under complement. The swap construction preserves both
    correctness (proved here, inline) and running time (`swapHalt_polyTime`). -/
theorem p_closed_complement {L : Language} (h : inP L) : inP (compl L) := by
  obtain ⟨n, tm, hdec, hpoly⟩ := h
  refine ⟨n, TM.swapHalt tm, ?_, swapHalt_polyTime hpoly⟩
  intro input
  obtain ⟨hhalt, haccept⟩ := hdec input
  refine ⟨swapHalt_halts hhalt, ?_⟩
  rw [swapHalt_accepts_iff_rejects]
  -- Goal: rejects tm input ↔ compl L input  (= ¬ L input)
  constructor
  · intro ⟨k, hreject⟩ hL
    obtain ⟨k', haccept'⟩ := haccept.mpr hL
    exact not_accept_and_reject tm input k' k haccept' hreject
  · intro hnL
    obtain ⟨k, hh, hk⟩ := hhalt
    cases hh with
    | accept => exact absurd (haccept.mp ⟨k, hk⟩) hnL
    | reject => exact ⟨k, hk⟩

end PNP.Complexity
