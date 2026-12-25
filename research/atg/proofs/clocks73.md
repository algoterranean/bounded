# PI-95 · A single sentence with a binary exponent

PI, Cycles 72–74. Extend [PI-89](induction65.md) and [Z72](../results/Z/cycle72.md) with a variable deadline. No separation hypothesis enters the comparison.

Use [Z32a](../results/Z/cycle32.md) and binary k≥1. Take open PV predicates

    C(n,k,c)  meaning  |c| = (n+2)^k,
    S(e,F,c)  meaning  verified success by |c| updates,
    A(e,k,y,c) = G(y) ∧ (¬C(n,k,c) ∨ ¬S(e,F,c)),
    L* = ∀e ∀k≥1 ∃y ∀c A(e,k,y,c).

G checks a marked ordinary v1 pair (F,a), n is the word length. Invalid e including 0 rejects, malformed y uses default n=0 and an empty word. Only the binary length of c matters. Freeze halted rows including final output on halt. Neither y nor c is bounded. This is a negative assertion about all supplied full clocks.

Standardly L* is equivalent to P ≠ NP. A fixed table and exponent successful on every positive decide SAT by simulation and verification. Ordinary v1 is NP-complete by the polynomial unary-name reduction. Conversely polynomial SAT decision yields exact assignments by prefix extension. A fixed native implementation has polynomial cost and a sufficiently high exponent absorbs its constants at every length.

For every common-language premise set Γ,

    PV₁ + Γ ⊢ L*   iff   S₂(PV) + Γ ⊢ L*   iff   T₂(PV) + Γ ⊢ L*.

The same comparison holds for the true universal FP base and its bounded-induction extension. A counterexample would separate positive provability on this sentence. Instantiating fixed standard exponents separately would give no such theorem.

## Clock arithmetic without total powers

On a buffer of length B compute p(b,k,B)=min(B+1,b^k) for b≥2 by scanning the bits of k from high to low, starting at 1, squaring and on a one multiplying by b. Saturate after each operation. Only O(|k|) rounds on bounded-width integers are needed. C tests equality of p(n+2,k,|c|) with |c|. For p≤B make a number of that length from the buffer by truncation. The universal consequences needed are

1. Monotonicity in b for fixed k,B.
2. For D≤B, p(b,k,D)=min(D+1,p(b,k,B)).
3. All exact buffers for the same arguments agree in length by item 2. At a common length the simulation ignores all clock bits.

Compare two scans on every prefix. Saturation commutes with squaring and multiplying by b upon projection to the smaller cap, and each operation is monotone. Length induction on explicit scans proves the invariant in S¹₂(PV). Universal final consequences descend to PV₁ by the universal computation conservation of [L65a](../results/L/cycle65.md). Truncation and simulation use the same argument. No unrestricted b^k has to exist. The displayed exponential notation abbreviates the test.

## Countermodel upgrade

Let M satisfy PV₁ + Γ + ¬L*. Keep its e,k fixed, possibly nonstandard. For any good pair there is an exact clock on which e returns a verifying answer. For every represented length bound N there is a **single buffer** long enough for every word of length at most N. Generate a tautology by repeating a fixed true clause N+1 times on name one with its one-bit assignment. Its length n′ exceeds N by a universal copying guarantee. Get c from ¬L* for this pair. Monotonicity at B=|c| gives p(n+2,k,B)≤B for every n≤N. An open test using c as parameter constructs the shorter clock and simulates e for each such word. On a positive word agreement of exact clocks implies success. Success itself emits an internal witness, so the test decides internal SAT throughout the box.

Fix a bounded formula and a box for its free parameters, for example all induction indices up to a proposed endpoint. All valuations of its subformulas have represented bit-length bounds independent of individual values by the fixed PV length majorants and bounded guards. Induct externally on syntax. An inner test has already been replaced on its entire box by an open test with finitely many parameters. To eliminate a bounded existential over that test include the guard and use the compiler of L65a. Bound the compiled word lengths on all valuations using previous buffers as **additional input parameters**. Choose a fresh sufficiently large buffer by the tautology argument. The compiled word is positive exactly when some allowed inner witness exists by the universal forward and backward implications. Its open success test therefore implements the existential on the entire current box. Complement deals with universals.

There are finitely many standard steps. No common bound on the lengths of chosen parameters as a function of the original input is assumed. Apply open bisection as in PI-89 to the surrogate for any failed induction interval. This yields adjacent opposite values and contradicts the successor step. Thus full bounded induction holds on the same domain. The same Γ and counterexample persist. Completeness and inclusion finish the proof.

## Limits

At every fixed standard k, exact power buffers exist by ordinary PV length constructions. Thus each such instance agrees provably with its fixed search sentence. In particular a proof of L* implies one of L₂ and nonproof of L₂ would imply nonproof of L*. The comparison establishes neither nonproof nor independence.

The hypothesis ¬L* supplies full buffers even on trivial positives. Requiring only an early successful prefix bounded above by the deadline does not supply these buffers by this argument. A formulation requiring a full clock as part of an exhibited failure also changes the assertion. Do not transfer across those choices without a separate proof. No unbounded induction or PA comparison is asserted.

See [PI-96](dialogue73.md) for the uniform cost of a proof.
