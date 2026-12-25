import PNP.Complexity.Verifier
import PNP.Complexity.NTMCombinators

/-! The proved verifier-to-NTM construction, isolated from the legacy
flat-encoding forward-direction axiom. Polynomial budget construction,
recognition, and time are all supplied by checked finite-machine proofs. -/
namespace PNP.Complexity
open PNP.Strings PNP.TM PNP.Problems

/-- **The poly-time arithmetic measure phase exists (now a THEOREM — no axiom).** For each
    polynomial `p` there is a deterministic TM `Mb` that, from `initTape input`, lays the exact
    budget block for bound `eval p |input|` (`budgetTapeFor`) within a *polynomial number of steps*
    (`RunBounded` with bound `eval pM |input|`) — the elementary fact **"polynomials are
    unary-polynomial-time computable."**

    Formerly the last interface axiom; discharged in `NTMCombinators` as
    `measureMachine_polyBounded_proof` (§4e/L1): the on-tape arithmetic pipeline's step count is a
    `Polynomial.PolyDom` Nat-bound (every component — `measureN`, `measurePrelude`, the Horner fold,
    the postlude variants, the scrap-length magnitude — is a polynomial in `|input|`), lifted to
    `eval pM` by `runBounded_mono`. -/
theorem measureMachine_polyBounded (p : Polynomial) :
    ∃ (Nb : Nat) (Mb : TM Nb) (pM : Polynomial),
      ∀ input : BitString,
        ∃ tf : Tape, RunBounded Mb (initTape input) tf (Polynomial.eval pM input.length) ∧
          tf.TapeEquiv (budgetTapeFor (Polynomial.eval p input.length) input) :=
  measureMachine_polyBounded_proof p

-- ============================================================================
-- Section 2: Backward direction — the proved bounded guess-and-check construction
-- ============================================================================

/-- **Verifier ⇒ NTM (backward direction), real proof.** Given a polynomial-time verifier, the
    bounded guess-and-check NTM `boundedGuessCheck Mb tm` recognizes exactly `L` (by
    `boundedGuessCheck_accepts_iff_exact` at `B = eval p |input|`, using the measure machine's
    `RunBounded → RunTo`) and runs in polynomial time by `clauseB_of_measureBound` (the §4e
    assembly — `nPolyTime` is a theorem, not an axiom). -/
theorem verifier_to_np {L : Language} (h : inNP_verifier L) : inNP L := by
  obtain ⟨N, tm, p, hpoly, hspec⟩ := h
  obtain ⟨Nb, Mb, pM, hMb⟩ := measureMachine_polyBounded p
  obtain ⟨q, htime⟩ := hpoly
  refine ⟨_, boundedGuessCheck Mb tm, ?_, clauseB_of_measureBound Mb tm p pM q htime hMb⟩
  intro input
  obtain ⟨tf, hRunB, hTE⟩ := hMb input
  rw [boundedGuessCheck_accepts_iff_exact Mb tm input
        (Polynomial.eval p input.length) tf (runBounded_to_run hRunB) hTE]
  exact (hspec input).symm

end PNP.Complexity
