# L2797 — literal normalized PA derivability

Clean Lean 4.26 replay of 17 principal endpoints, across four modules. Standard axioms only; no sorryAx.
- NormalizedLaws2797 (7): literal closed universally quantified HBL2 and numeral-pair HBL3 in every ModelsPA structure, standard exact corrected numeric PA checker and HilbertPA equivalence, fixed HBL1 all-model truth.
- CodeTransport2797 (6): standard numeral codes are the actual arbitrary-model NumRel witnesses; generic polynomial formation transports exact syntax-substitution codes across standard embeddings, specialized to the literal normalized provability predicate.
- NormalizedCon2797 (3): actual fixed-formula HBL2, standard truth of its consistency formula and actual HilbertPA nonrefutability of that consistency formula.
- NormalizedFixed2797 (1): actual fixed-formula HBL3, including the exact double normOf2797 instantiation (not merely semantic q satisfying an unspecified provability predicate).

Together these are all-model HBL1–3 for the same literal normalized predicate, whose standard provability equals the actual PA proof checker. Classical first-order completeness yields the external theorem-to-theorem HBL rules, and the classical diagonal lemma applied to this arithmetic formula gives the standard second-incompleteness consequence. They remain external metatheorems, not Lean-certified completeness/fixed-point construction; no assertion that the entire second-incompleteness theorem or any PA P-vs-NP independence result is machine-checked. Original syntactic OrderProvTrace HBL3 remains separate.

Replay: from root, `L2797/replay.sh NormalizedLaws2797 CodeTransport2797 NormalizedCon2797 NormalizedFixed2797` using the full role path under C2793_C2800. Compiled cache separately archived.
