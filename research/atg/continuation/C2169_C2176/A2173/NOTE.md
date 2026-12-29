# A2173 — Shared coefficient DAG for the original fixed-interface arithmetic UNSAT certificates

A2165 constructed exact GF(2) original-generator coefficient identities for fixed-interface stars. This cycle replaces individually expanded coefficients with an actual hash-consed addition/multiplication DAG and an explicit list of the original generators, coefficients, claimed right-hand sides, and Gaussian span witnesses. Each gate refers only to earlier gate IDs; zero/product identities and commutative interning preserve meaning. The repeated reconstruction uses the identical original fixed-star compiler, recomputes the affine hulls, labels and spans from the input, and verifies each returned span mask by XOR; a missing span is independently checked by rank increase. It does not trust arbitrary supplied polynomial assertions.

The fixed-star compiler soundness is the mathematical argument in A2165; gate sharing does not itself give an arbitrary polynomial identity tester. With local quotient width w, the existing pair-label construction bounds the shared certificate by poly(explicit input, Δ) 2^(3w). Exact expansion is a separate check: all six small SAT/UNSAT fixtures (Δ=2,3,4) independently expand every gate and verify every coefficient identity against the original polynomial generators, including Boolean square relations. Larger fixtures use byte-identical deterministic reconstruction and Gaussian tags, with eight random Boolean evaluations of every identity as diagnostics only, not a proof of an arbitrary DAG identity.

| Defect Δ | Local width | Shared gates | Claims | Span tags |
|---:|---:|---:|---:|---:|
| 10 | 2 | 300 | 1,339 | 1,582 |
| 34 | 2 | 924 | 14,419 | 17,686 |

The larger Δ=34 artifact digest is a9f5b05a97677472b2f19915eea61766a4a47305ce5f76eeafea59a7b01bbb98; it is a reproducibility fingerprint, not evidence of correctness. The artifact can be serialized as JSON with original input, gate list, coefficient vectors, claims and Gaussian tags. Six small checks use exact expansion; six accompanying Lean lemmas validate local Boolean DAG evaluation preservation and simplification, four axiom-free. This is a real scalable fixed-star implementation, not proof of arbitrary-interface certificate coverage or ordinary PV₁ independence.
