import PNP.Problems
import PNP.TM.Execution
import PNP.Complexity.Polynomial
import PNP.Complexity.TimeComplexity

/-!
# NP via Polynomial-Time Verifiers

The verifier-based definition of NP is often more intuitive than the
nondeterministic one. A language `L` is in NP if there's a deterministic
polynomial-time TM `V` — the *verifier* — and a polynomial `p` such that
`x ∈ L` iff some short certificate `c` (with `|c| ≤ p(|x|)`) makes `V`
accept the pair `(x, c)`.

Intuitively, the certificate is the "solution" the nondeterministic
machine would have guessed; the verifier checks it.

## Encoding

We encode the pair `(input, cert)` as `input ++ cert`. The verifier can
read `|input|` symbols off the start of the tape and treat the rest as
the certificate. (A real implementation would need a length prefix or a
separator symbol — we abstract over that here.)

## Equivalence

The verifier and nondeterministic definitions are equivalent. The proof
appears in `NPEquivalence.lean`.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

-- ============================================================================
-- Section 1: Encoding (Input, Certificate) Pairs
-- ============================================================================

/-- Combine an input and a certificate into a single bitstring. -/
def encode (input cert : BitString) : BitString := input ++ cert

-- ============================================================================
-- Section 2: The Verifier-Based NP
-- ============================================================================

/-- `L ∈ NP` (verifier-based): there's a polynomial-time verifier and a
    polynomial bound on certificate length such that `x ∈ L` iff some
    short certificate makes the verifier accept. -/
def inNP_verifier (L : Language) : Prop :=
  ∃ n, ∃ tm : TM n, ∃ p : Polynomial,
    polyTime tm ∧
    ∀ input, L input ↔
      ∃ cert : BitString,
        cert.length ≤ Polynomial.eval p input.length ∧
        accepts tm (encode input cert)

end PNP.Complexity
