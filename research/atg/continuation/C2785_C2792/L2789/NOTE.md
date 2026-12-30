# L2789 — actual full bounded-grammar truth synthesis and normalized HBL3

Five modules rechecked with pinned Lean 4.26 and the restored historical and later actual PA-source dependencies. 24 printed principal endpoints, all standard Lean axioms (propext, choice, quotient soundness), no sorryAx.

1. OrderBoundTransport2789 (6): actual arbitrary equality substitution and four bound transports, using final OrderProvRel leaves.
2. OrderOperands2789 (2): arbitrary unevaluated term operands, both signs of lt/le, with actual equality substitution and internal numeral-order proof.
3. NestedOrder2789 (1): recursive BOrder syntax truth synthesis, positive and negative signs.
4. BoundedFinal2789 (9): exact substitution/lift commuting with order operators and bounds, normalization of the actual literal Bounded grammar (including substitution, arbitrary terms and Boolean operators); bounded_all_proof and bounded_truth_to_proof are literal all-PA-model truth-to-proof syntheses with actual variable guards and formula codes.
5. NormalizedHBL2789 (6): actual arbitrary existential-introduction leaf, existential-bounded truth-to-proof; normMatrix2789 is the literal substituted bounded matrix of the actual OrderProvTrace_sigma; normProv2789 is its existential closure and has exact modelwise semantic equality with OrderProvRel. The positive proof theorem constructs actual proof codes of the instantiated normalized predicate. normHBL3_semantic proves positive introspection for this literal normalized predicate, with actual numeral code and final gQuantOrder existential-introduction leaves.

**Scope:** positive introspection is for the chosen normalized literal provability predicate, not the original syntactic OrderProvTrace predicate. Semantic equivalence alone does not provide syntactic proof transport to that older predicate. No assertion of completed original HBL3 or PA independence; a fully integrated normalized derivability-condition sentence suite is next. This is genuine all-model proof synthesis, not merely an abstract interface or finite test.

Recheck: `./research/atg/continuation/C2785_C2792/L2789/replay.sh OrderBoundTransport2789 OrderOperands2789 NestedOrder2789 BoundedFinal2789 NormalizedHBL2789` from repository root. The compiled object SHA256s are separately recorded; the object archive is a reproducibility cache, not a substitute for tracked sources. No public push.
