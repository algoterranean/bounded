# G1078 — Genuine three-way sparsity and verified local-optimum normalization rows

## New exact finite theorem (Lean checked)

For a homogeneous quadratic system over F₂ specified by n named original variables and m literal rows of at most three monomial slots each, let D be the number of distinct original-variable/row incidences, including repeated variables within a row only once. Construct one additional coordinate for every genuinely present pair (row, variable); no dummy or padded coordinates appear. Rewrite each monomial using the row copies and impose an equality path from each root to all its copies. Over F₂ each equality is the homogeneous quadratic u²+v²=0.

The actual executable enumerations are finite lists obtained by filtering the row support against the complete original variable list, attaching the membership evidence, and enumerating one equality edge for each copy. The checked row and coordinate lists have exact lengths **m+D** and **n+D**, respectively; the coordinate list is nodup and exhaustive. D equals the sum of actual distinct row-support sizes. The rewritten row has exactly the same number of distinct variables as the original, and each coordinate belongs to at most three polynomial equations (one rewritten source row and up to two equality rows). Each row has at most three monomial occurrences. In particular, if the original row has at most three distinct variables, then all three sparsity constraints simultaneously hold: at most three monomials per row; at most three distinct coordinates per row; at most three equations containing each coordinate. Under that source promise, D≤3m, at most 4m rows and n+3m coordinates.

In contrast with G1077, repeated variables within a single monomial or several monomials remain the same variable within that row. This is important: the three-slot padded compiler could have six distinct coordinates per rewritten source row.

For each source projective point, there is a unique coordinate-only matrix point W satisfying symmetry, all 2×2 minors zero, nonzero condition, and the corresponding linear rows in W. Projecting the diagonal to original coordinates recovers the source point; every matrix point is exactly the outer product of the unique lifted point reconstructed from this projection. Thus the point correspondence is a genuine bijection, including the absence of any point for an infeasible source. No rank factor is supplied in the matrix encoding. The direct diagonal extraction and linear-lift identities from G1077 apply unchanged.

## Actual gate language and comparator/mux normalization tail

The typed source row generator now covers input chart guards, constants, copies, NOT, XOR, AND and fixed-output equality, using the exact homogeneous F₂ polynomial slots. Actual row evaluation is equivalent to each intended gate condition; each typed row has ≤3 original variables, without any fanout or shared-chart restriction. The full deduplicated compiler theorem applies directly to any finite array of these rows.

For equal-length little-endian cost words, the pair-state comparison (less, equal) starts at (false,true) and recurs from the most significant bit. For each next bits a,b its update is
    less' = less OR (equal AND NOT a AND b),
    equal' = equal AND NOT(a XOR b).
The actual Boolean function is verified against exact natural-number unsigned value for every equal-width pair of input words, and a shared comparison bit selects the neighbour iff its exact cost decreases. Hence the normalized map has fixed points exactly at local optima, and at least one fixed point on every finite space by finite potential minimization. This does not assume that the original neighbour map is improving.

The comparison update is also compiled to nine actual typed homogeneous gate rows (OR synthesized as XOR plus AND); one cost comparator of w bits uses precisely 2+9w rows including initial constants. Each actual mux uses four rows with a shared comparison bit, then one fixed-output equality. An r-bit normalization tail uses exactly 2+9w+5r literal gate rows. Every supplied satisfying true-chart assignment gives exact unsigned comparison and mux semantics. The abstract fresh-wire comparator and mux gadgets each have an explicit checked unique extension for every input-bit assignment; they are not merely sound under a hypothetical witness.

Combining the comparison chain, shared muxes and fixed-output equalities gives an actual theorem normalizationTail_local_optimum: any true-chart satisfying assignment whose supplied candidate/cost wire lists agree with the designated neighbour and cost programs yields a genuine local optimum. This removes the previous unverified comparator and mux correctness premise. The global neighbour/cost program's compiler correspondence remains exposed as the required input interface; the typed arbitrary row source, shared chart, and sparse rank-only point adjoin without fanout assumptions.

## Exact scope

All statements above concern ordinary finite semantics, with executable row/copy/compiler definitions and Lean proof verification. The bit width, actual named variable dimension and row lists must be charged in a conventional explicit input representation. Generic variable-copy and rank-one minor identities are standard; this is an exact quantitative parsimonious compiler theorem, not a priority claim for copy gadgets.

The fresh-wire results verify local extension. A globally allocated circuit source with constraints linking all blocks and the source N/C programs still needs a fully literal indexing/array assembly and formal proof that the chart equals one (the existing G1025 ordinary proof gives the chart argument, but is not a proof about arbitrary typed row arrays). We have not yet verified old-language PV₁/TV⁰ translation of the actual circuit arrays or an internal T₂¹ proof, nor a new weak-model transfer. The usual PLS classification and conditional lower bound require external known bounded-arithmetic results and the unproved hypothesis PLS⊄FP. No unconditional circuit lower bound, independence result for P≠NP, or arbitrary-quadrics point totality is claimed.

## Verified source inventory

Pinned Lean 4.26.0 / Mathlib 4.26.0, actual compiled .olean files and clean dependency prints; the new declarations by module:
- PaperIVBalanced1078.lean (10): literal per-(row,variable) enumeration and deduplicated term rewriting.
- PaperIVBalancedPoint1078.lean (8): equality paths and exact unique coordinate-only point extension.
- PaperIVBalancedIncidence1078.lean (15): ≤3 equations containing each coordinate, ≤3 monomials per equation.
- PaperIVBalancedSize1078.lean (16): exact row and coordinate lengths, exhaustive nodup coordinate list, support bound and canonical sparsity.
- PaperIVBalancedGate1078.lean (7): actual gate source and simultaneous sparsity bounds.
- PaperIVBalancedNormalize1078.lean (6): actual unsigned comparison, exact normalized word, fixed-point equivalence and existence.
- PaperIVBalancedCompareRows1078.lean (9): 9-row comparator, 4-row mux, linked chain and exact unsigned semantics from literal gate equations.
- PaperIVBalancedFresh1078.lean (4): actual fresh block extensions and uniqueness.
- PaperIVBalancedLocalOptimum1078.lean (4): normalization tail and cost-coherent local-optimum extraction.
- PaperIVBalancedFinal1078.lean (3): every coordinate point recovers a source point and round-trips, totality equivalence, exact equality of distinct-variable row support.
Total 82 named theorems. See PAPER_IV_BALANCED_AXIOMS_1078.txt and PAPER_IV_BALANCED_1078_SHA256SUMS.txt.

## Primary prior context

The result uses the standard finite PLS normalized potential model and its previously established bounded-arithmetic relationship:
- Johnson, Papadimitriou, Yannakakis, *How easy is local search?*, JCSS 37 (1988), 79–100, [DOI](https://doi.org/10.1016/0022-0000(88)90046-3).
- Buss and Krajíček, *An Application of Boolean Complexity to Separation Problems in Bounded Arithmetic*, Proc. LMS 69 (1994), 1–21, [DOI](https://doi.org/10.1112/plms/s3-69.1.1), [author page](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Si2Ti2sep/index.html).
See G1025 and G1077 for the paper-level geometric construction and earlier padded compiler. Independent novelty review remains required.
