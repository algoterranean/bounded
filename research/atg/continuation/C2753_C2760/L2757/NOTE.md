# L2757 — Genuine Hilbert derivations close bounded schema assumptions

Direct PA proof-theoretic route. No BRCP/PaidEscape, no HBL3 or PA independence claim. Importantly, the previous cycle's two missing *syntactic derivations* are now genuinely kernel-proved, not inferred from semantic completeness.

## Actual proof-theoretic closure

- HilbertND2757: natural deduction combinators implemented as actual HilbertPA implication derivations via local HLocal discharge, classical C, K/S, actual equality, quantifier distribution/shift, quantifier introduction and existential elimination with exact de Bruijn context shift. No new axiom or theorem oracle. Propositional conjunction/disjunction rules and neg-introduction syntactically derived.
- ArithmeticND2757: actual Peano successor/addition/injectivity and congruence proofs (not merely truth), existential contradiction, actual_lt_zero and actual_bound_base. The latter derives the exact original dallBelow .zero f for every formula f in actual old HilbertPA.
- OrderSplit2757: derives actual PA predecessor dichotomy using the explicit induction schema; constructs actual old Hilbert proof of x<S(t)→(x<t∨x=t) for arbitrary terms x,t, via actual witnessed order equation, injectivity, equality congruence and predecessor elimination. This is the key arithmetical case split needed for the bounded step.
- BinderAlgebra2757: exact syntactic substitution composition and capture-avoiding lifting/instantiation lemmas for arbitrary formula trees (including quantified bodies), boundUse and boundEqualUse. actual_bound_step proves the original exact historical dallBelow t f→(instAny f t→dallBelow (S t) f) in actual old HilbertPA for *every* f and t (a stronger scope than closed t required). No classical completeness oracle used.
- ExactBound2757.actual_bounded_schemas fully discharges L2749's explicit BoundedSchemaHilbert premise. bound_hilbert_exact and bound_numeric_exact prove unconditional exact standard equivalence of L2749 BoundProvTrace to old corrected HilbertPA and numeric checker. Thus previous positive bounded universal arbitrary-model proof synthesis no longer has an unverified standard-checker schema premise. Still no assertion of arbitrary-model equivalence between different literal proof predicates.

## Negative bounded existential

- ExactBound2757.actual_bounded_dual is an actual HilbertPA derivation of historical dallBelow t (¬f)→¬dexBelow t f, for arbitrary f,t. DualLeaf2757 implements exact code of ¬dexBelow and this duality as a literal Sigma1 guarded schema with existing closed bound and one-binder QF substitution guard; every accepted standard leaf is proven an old actual Hilbert theorem.
- DualTrace2757 / DualConcat2757 / DualClosure2757 / DualStandard2757: integrate duality into new DualProvTrace, preserve actual arbitrary-carrier nonstandard proof concatenation, MP, generalization, contraposition and semantic HBL2. Exact old standard numeric/Hilbert equivalence is unconditional; uses actual_bounded_schemas, not a premise.
- DualSynthesis2757 constructs genuine arbitrary-carrier proofs of negative bounded existential with fixed QF body using positive bounded universal proof of negated body and exact guarded duality. DualLiteral2757.neg_ex_truth_to_proof is a literal all-model formula: for arbitrary bound (nonstandard allowed), finitely many guarded internal numeral codes for parameters, true negation of actual dexBelow gives actual internal proof of the exact negated historical dexBelow code in DualProvTrace. No standard-only transfer.

## Remaining boundary

All four truth polarities for one-binder QF body have substantial support (L2741 existential true/universal false; L2749 positive bounded universal now exact, L2757 negative bounded existential exact). Need complete bounded-formula closure including actual positive bounded existential and negative bounded universal with explicit historical guard conjunction and negation, then nested bounded quantifiers. Prior paired formula substitution guard was QF body only; actual binder algebra is proved here for arbitrary syntax but general arbitrary-model nested substitution trace is not yet constructed. HBL3 requires all bounded truth-to-proof and actual Sigma1 witness introduction for the fixed prov predicate, plus remaining textbook PA correspondence caveat. Nothing here establishes the separator ¬D→Con(PA), PA independence, or P vs NP independence.

Replay in bounded-repro:

    research/atg/continuation/C2753_C2760/L2757/replay.sh HilbertND2757 ArithmeticND2757 OrderSplit2757 BinderAlgebra2757 ExactBound2757 DualLeaf2757 DualTrace2757 DualConcat2757 DualClosure2757 DualStandard2757 DualSynthesis2757 DualLiteral2757

Cold restored sixteen exact historical PA archives by recorded SHA256, safe relative .olean entries only. Source records preserved. Pinned Lean 4.26.0 with historical Mathlib archive. No full historical rebuild or remote push. New source and Markdown retained, logs/manifests + compatible cache for rechecks.
