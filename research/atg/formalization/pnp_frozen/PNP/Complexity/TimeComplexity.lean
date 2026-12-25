import PNP.TM.Execution
import PNP.Complexity.Polynomial

/-!
# Time-Bounded Computation

A TM *runs in time* `t` on a given input if it halts within `t` steps. A
function `f : Nat → Nat` is a *time bound* for a TM if, on every input of
length `n`, the TM halts within `f n` steps. A TM is *polynomial-time* if
some polynomial bounds its running time.

## Notes
- We measure running time as the step count to first halt.
- The time bound depends only on input *length*, not content — this matches
  the standard complexity-theoretic convention (worst case over inputs of
  a given length).
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM

-- ============================================================================
-- Section 1: Time-Bounded Halting
-- ============================================================================

/-- `tm` halts on `input` within `bound` steps. -/
def runsInTime (tm : TM n) (input : BitString) (bound : Nat) : Prop :=
  haltsIn tm input bound

/-- `tm` runs in time `f` if every input of length `n` halts within `f n` steps. -/
def timeComplexity (tm : TM n) (f : Nat → Nat) : Prop :=
  ∀ input, runsInTime tm input (f input.length)

/-- `tm` runs in *polynomial* time if some polynomial bounds its running time. -/
def polyTime (tm : TM n) : Prop :=
  ∃ p : Polynomial, timeComplexity tm (Polynomial.eval p)

-- ============================================================================
-- Section 2: Basic Properties
-- ============================================================================

/-- A polynomial-time TM halts on every input. -/
theorem polyTime_halts {tm : TM n} (h : polyTime tm) (input : BitString) :
    halts tm input := by
  obtain ⟨p, htime⟩ := h
  exact ⟨Polynomial.eval p input.length, htime input⟩

end PNP.Complexity
