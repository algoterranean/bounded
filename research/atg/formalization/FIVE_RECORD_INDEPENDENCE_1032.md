# Exact literal F5 coefficient-certificate independence (Cycle 1032)

## Closed theorem-level result

`ATG.FiveBoundedRecord.FiveSentence_TV0_independent`:
```lean
¬ Provable TV0Axiom FiveSentence ∧
¬ Provable TV0Axiom (.not FiveSentence)
```
`ATG.FiveBoundedRecord.FiveSentence_V0_independent` gives the same two nonproofs in literal V0.Axiom. These are actual statements in the checked two-sorted proof calculus, not conditional proof sketches or external lower-bound transfer hypotheses.

The exact closed sentence is `allN (someN (someS (bounded Syn.check)))`: for every number n there is a positive degree d and a finite binary word carrying the explicit coefficient, quotient, and accumulator tables for n+1 squarings in a monogenic quotient over F5, with the final polynomial equal to 2. The modulus is flat and explicitly monic at d. Coefficients use five one-hot bits, not an exponentially succinct sparse code. All quantifiers inside the checker are bounded by literal polynomial terms in n,d or fixed numerals, all polynomial coefficients and schoolbook recurrence operations are checked in the ordinary language 0,1,+,×,≤,bit. No irreducibility oracle and no primitive exponentiation symbol.

The exact ordinary geometric correspondence is PI1016/FivePowerPath. The path reduces to r^(2^(n+1))=2; a valid polynomial certificate produces a root in a monogenic quotient. Even reducible moduli cannot avoid the lower bound: a genuine irreducible factor gives a residue field containing that root. All these implications are kernel checked, and the genuinely irreducible binomial attains the exact degree. This is an algebraic certificate representation theorem, not a statement that every geometric encoding is hard.

## Verified source

* FiveBoundedRecord.lean (15): literal syntax, exact standard semantics, one-hot read semantics, modular equalities, actual decoded polynomial identities via signed prefix convolution accumulation, exact modulus degree, whole repeated-squaring identity, universal degree lower.
* FiveRecordModel.lean (18): all actual finite coefficient table cells from an explicit finite word; standard witness on every input from actual binomial and quotient rows; trim preserves check; scope of literal formula; genuine standard model truth; omitted witness in actual canonical polynomial-cut model at input n=[(i+2)^2] by coordinate Łoś and exponential dominance; both nonproofs in literal TV0.
* FiveRecordConsequences.lean (5): actual stored word length strictly exceeds 2^(n+1), not merely d numerically; both nonproofs in literal V0.
* Earlier FivePowerDegree/Quotient/Path/FlatCode/SquaringRecord (46) checked actual classical algebraic core. Total newly checked 38 declarations in this pass, plus 46 previous ordinary algebra declarations.

Both models satisfy the actual V0+monotone circuit value axiom presentation of TV0 (Cook–Nguyen identification, cited previously). Formal proof calculus soundness is checked. No additional proof axioms, sorry, finite-field oracle, or ordinary consistency assumptions inserted.

## Importance and limits

This completes a concrete ATG-motivated proof from exact field geometry all the way to a literal bounded-arithmetic independence theorem. The standard proof is constructive at arbitrary finite degree, while the canonical polynomial cut omits the enormous flat certificate. The independence is unconditional for **this literal flat-output totality statement** and holds in TV0 itself, hence V0. It is not an unconditional independence result for P≠NP, not a balanced short-witness theorem, and not all encodings of the geometric solution. Sparse symbolic output (e.g. the expression X^(2^(n+1))-2) removes the explicit flat-size lower and is not covered.

Classical binomial irreducibility and exponential growth obstructions are known; do not claim classical theorem novelty. The contribution is the explicit end-to-end formalization of a geometric certificate with an actual model-independent-checker construction; stronger novelty/significance requires the balanced certificate/resource-hull route. The next major target is polynomial-size, genuinely feasible witnesses but omitted by an explicit restricted-resource model, not more superpoly-output variants.
