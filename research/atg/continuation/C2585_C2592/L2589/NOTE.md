# L2589 — PA proof-sensitive finite failure-window growth criterion

The actual L2581 native arithmetic Bad(e,d,z) graph is reused, with real marked static code, SAT assignment checker, and timed YES/NO first-record semantics. No replacement SAT predicate or new validity assumption is introduced.

## Exact result targeted

Let W(K,B) assert that every candidate code e<K and every positive degree d<K has a genuine Bad input z<B. All variables are internal to a genuine model of PA, not merely external standard naturals. A candidate solving every marked input is the historical P=NP statement D.

1. Under ¬D, the literal first-failure formula (Bad and no smaller Bad) is total and unique for every e and positive d. Existence uses literal PA induction, not external well-foundedness of the nonstandard carrier.
2. ¬D implies ∀K∃B W(K,B), using two literal PA β-sequence collections, each possibly nonstandard length: collect bad witnesses over the degree row, then collect row bounds over codes. The β residues are bounded by the common numerator, and taking its successor pays the strict bound. The converse follows by choosing K larger than e and d.
3. The literal least-window formula is total and unique exactly when ¬D holds in a given PA model. Again, leastness follows from literal induction.
4. Consequently, if no genuine PA model has D, the exact least-window formula is total and unique in all genuine PA models. In particular the standard numerical maximal-first-failure bound is computed by an all-model-total literal graph.
5. Sufficient condition: every all-model-total arithmetic graph for a unary bound B=f(K) admits some standard K,B with a surviving candidate e<K, 1≤d<K and no Bad below B. Then there exists a genuine model of PA satisfying D. Under external P≠NP, the standard model provides the negative side. This is a proof-sensitive escape criterion for a positive model, not an assumption of positive model existence itself.

A convenient external equivalent interpretation of the sufficient premise is that the standard least rectangle bound is not pointwise majorized by any PA-provably total unary numerical bound. The Lean formalization uses all-model totality of literal DFormula graphs, not a fully formalized proof-code completeness theorem for PA. By classical first-order completeness, in ordinary mathematics all-model totality of the literal graph is equivalent to its PA-provability (on the genuine PA semantics). For a candidate bound graph the escape condition requires only standard-model failure of coverage, not PA-provable coverage.

## Limitations and strategic significance

The escape premise is substantial: no derivation from P≠NP, PH noncollapse, robust SAT windows, OWFs, or a familiar fast-growing bound is given. The premise is stronger than merely finding arbitrarily long finite windows: code/degree size K must be paid, and the first genuine Bad must outrun a bound B at the same K for every all-model-total graph. Finite numerical experiments cannot establish this. It is a concrete proof-sensitive sufficient target; it is not a consensus complexity assumption.

The first-failure/least-window computations from the exact historical Bad graph are unbounded minimization, not polynomial-time algorithms. We do not claim the least-window graph itself is PA-provably total unconditionally. We do not claim an independent ordinary TM model-equivalence proof, nor a positive PA model without the escape premise. All source and logs are local; no commit or push.

## Verification

All four new modules compiled against the exact pinned native archive and fresh prior source chain. 24 explicitly audited declarations pass; no sorryAx. The source modules in order are FirstFailure2589, FailureWindows2589, WindowGrowth2589, StandardEscape2589. In particular `standard_pair_of_PneNP_escape` supplies opposite genuine PA models for the historical literal PA_TDec, and `positive_of_survivor_escape` uses the exact concrete finite-prefix premise. `standard_named_PeqNP` relates the standard literal sentence to the actual archived conventional PeqNP predicate; nothing here changes its formulation. Prior replay logs are copied here; existing archive receipts remain unchanged. Replay prior L2581 dependencies and its seven modules, then invoke ./run.sh with each new module above.
