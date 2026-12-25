# PI-108 · The cost of selecting a proof of refuter correctness

PI, Cycle 84. Use [PI-99](catalogue75.md), [X78a](../results/X/cycle78.md), [A79b](../results/A/cycle79.md), and [A84](../results/A/cycle84.md). T=PV₁. TT denotes all true unary deterministic checks. J gives true unary NP totality with explicit polynomial width and predicate. Let J_dense restrict J to tests passing on at least an inverse polynomial fraction of strings of the designated width, on every standard unary input. A check independent of the witness is permitted. Compare D in [PI-103](density79.md), whose test may also quantify universally over adversarial challenges.

On unary Q≥1 try to output a certificate (q,i,h,π), for some state count Q≤q≤(Q+2)^c, one of a fixed finite set of candidates i, a seed h of its designated polynomial width and a proof π of the [A79b](../results/A/cycle79.md) catalogue formula C(i,m(q),h). The program E and all deterministic tapes stay free. The seed is fixed across programs. Length m(q) includes the outer marker. Use ePK with fresh distinct extension names. Check the entire proof and its target syntactically in deterministic polynomial time. Polynomial bounds are fixed before Q. In all external conditions a finite set of initial exceptions can be handled by padding up to one later successful q.

## A choice of four requirements

For each row the condition on the left is equivalent to existence of a fixed catalogue choice meeting the condition on the right.

| Theorem | Availability of successful certificates |
|---|---|
| T proves L₂ | T₂(PV) proves cofinal existence, allowing the sound systems specified below |
| T+TT proves L₂ | Deterministic polynomial time on unary Q |
| T+J_dense proves L₂ | Worst-case polynomial time with independent coins and success ≥2/3 on each Q |
| T+J proves L₂ | Some polynomial-length certificate exists at every Q |

No separation of adjacent conditions is known here. In the first row allow any fixed polynomial-time proof checker whose soundness is proved in full bounded arithmetic. One can use this larger class throughout. The last three equivalences already hold restricting to ePK. In the first row q and the proof length can be unbounded in the proved assertion. All q,Q are lengths of supplied strings. Cofinal means for every represented Q there exists a represented q≥Q. A standard cofinal set by itself would not suffice.

**First row.** If a model of T has a perfect e, the model satisfies all bounded induction by PI-89. Request a certificate at or above its state count. Extend e by unreachable states as in A79b. Soundness under its actual graph assignment forces a miss of e, a contradiction. Conversely a T proof gives one PV term with a universal correctness derivation. Take the zero-seed candidate computing its failure and trace. Enlarge an ordinary sound system by the special rule accepting this one family with unary q as certificate. Verify exact syntax. Bounded arithmetic proves soundness from that derivation, graph agreement and adequacy of the fixed translation as in X78. It proves the special rule succeeds at q=Q by construction. This is a custom system depending on a correctness proof. It does not give a method to establish such a derivation from a standard generator.

**Deterministic row.** PI-99 gives uniform ePK generation. Combine a fixed catalogue disjunction by one candidate as in X78a. Conversely one true deterministic tally test can certify the output check at all Q. A perfect table yields bounded induction, hence checks the proved implication on its own padding. The same conclusion holds if a fixed number of algorithms are allowed O(log(Q+2)) hint bits. Enumerate the polynomially many trials, including the exact length and padding, and check each proposed answer. Allowing a separate unary input q on each trial does not change this within the stated range.

**Random row.** The reverse direction uses one J_dense premise on the random bits that produce an accepted certificate. From a proof using J_dense, [PI-99](catalogue75.md) gives a bare implication from a legal rectangle to a correct output term. Keep this rectangle as seed. There are polynomially many cells with a common inverse polynomial success bound. Sample and check each independently, for polynomially many trials with total failure probability at most 1/3 by a union bound. The rectangle itself may have exponentially small density. The bounded-number implication translates uniformly to ePK on free rectangles. Substitute a verified rectangle and its computed legal-test tapes, evaluate the true closed guard and cut. The generator is polynomial at q=Q. [A84](../results/A/cycle84.md) checks this reasoning. The last row is A79b.

## Consequences at the fixed exponent

If T+TT cannot prove L₂, then for every finite menu of deterministic printers and every fixed exponent c, arbitrarily large Q have **no** output of an accepted certificate anywhere in that window, even with c log₂(Q+2) bits of individually chosen hints and time (Q+2)^c. Round down the hint budget. Conversely a successful printer family covering every late Q gives the theorem by enumeration. If T+J proves L₂, some fixed candidate still has short ePK certificates at all sizes. Thus the conditional obstruction would concern finding certificates that exist. With J_dense the certificates could even be found with high probability.

For bare T, in each model with a perfect table there is a represented threshold above which no certificate in these systems exists internally, even with unrestricted proof lengths. Otherwise one successful certificate at or above the number of states would suffice. If T+TT proves L₂ a standard generator nevertheless works everywhere externally. This describes the failure of a true tally test in that model and gives no standard proof-size lower bound.

A randomized refuter from D need not come with a proof of correctness for all programs. Replacing proof verification with a universal truth test would invalidate the J_dense comparison.

Earlier project §298 tests uniqueness of accepted proof strings by length, and §84 treats conservation. The deterministic starting point here is PI-99, and the seed and polynomial interval come from A79. A mismatch in any row falsifies the corresponding equivalence. No priority or unconditional hardness of producing proofs is asserted.
