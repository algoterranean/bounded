# PI-94 · Fixed clocks and local decision errors

Cycles 72–75. PI with [Z72](../results/Z/cycle72.md), [X72](../results/X/cycle72.md) and [E74](../results/E/cycle74.md). Ordinary v1 for search. The separate decision test requires explicit acceptance or rejection by the deadline on every well-formed word. The output tape is ignored in the decision test.

## Comparison

For each fixed standard integer k≥1, take the inclusive deadline (n+2)^k. Write L_k for the ordinary search failure assertion, D_k for the assertion that every code fails on decision (false positive, false negative or timeout). For H equal to either, for every common PV-language premise set Γ,

    PV₁+Γ ⊢ H  iff  S₂(PV)+Γ ⊢ H  iff  T₂(PV)+Γ ⊢ H.

A mismatch of positive provability at any level falsifies the claim. No complexity assumption is needed. The power is fixed in the construction of the PV simulation, which checks the finite table, starts invalid codes rejected, and includes the last output action and halt. Replacing the fixed square by a fixed k changes the rectangle size but preserves the local transition invariant. Universal computations are certified by length induction on explicit arrays and the conservation step of [PI-89](induction65.md).

More generally it suffices that in each countermodel of the base to H one tuple of parameters yields an open decision test for every PV-compiled bounded existential over an open matrix. Earlier answers may enter subsequent tests. The [L65a](../results/L/cycle65.md) compiler encodes satisfying witnesses and projects solutions back. For search a perfect table supplies the test by verified success. For decision a perfect table supplies it by its bit. Negate for universal quantifiers and eliminate innermost first. This is a construction per fixed formula, without a truth predicate. Apply open bisection to the surrogate on any failed induction interval. An adjacent violation contradicts the step. This upgrades the same model to full bounded induction and preserves Γ and ¬H. Inclusion and completeness finish the comparison. The argument for decision requires no uniform extraction of a witness from a bare bit.

## A single local witness

For decision, test a word F by timeout, wrong bit on a variable-free word, or failure of the equation

    b(F) = b(F₀) OR b(F₁)

where b is acceptance by the word's own deadline. For the greatest occurring name d, restrict it to the indicated value and delete satisfied clauses and falsified occurrences. Both children have nonincreasing word length and strictly smaller maximum index. Preserve empty clauses. The empty conjunction defeats invalid codes. Restrict assignments by truncation and lift by filling unused bits with zeros and setting the branch bit.

If all checks pass up to a length bound then every positive has a path of satisfying restrictions ending in a true leaf, forcing acceptance up the path. From an accepted word choose an accepting child at each step. The final leaf is true and its empty answer lifts to a verifying assignment. For internal use these are deterministic paths lasting at most the initial maximum index, frozen at leaves. The open transition invariants on the explicit arrays are checked as above, and propagation failures yield adjacent violations by bisection. Conversely an inconsistent equation entails a semantic error on at least one of the three tested words. This proves equality of the failure horizons for every table, in PV₁. A local failure may give a list of semantic candidates. The bit triple alone does not identify which one is wrong, as [X72c](../results/X/cycle72.md) shows.

See Z72c and E74c for changes of exponent in the two native reductions. These are separate from comparing the proofs at a fixed k. See [Pich, pp. 7–9](https://www.karlin.mff.cuni.cz/~pich/elsarticle-template-num.pdf#page=7) for the circuit precedent. Section [PI-95](clocks73.md) treats a single exponent-quantified assertion separately.
