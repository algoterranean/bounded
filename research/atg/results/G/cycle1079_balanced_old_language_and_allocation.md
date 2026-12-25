# G1079 — Actual old-language rank-only transfer and globally allocated normalization

## 1. Variable-dimension sparse point/rank equivalence in every bare V⁰ model

This is a genuine extension beyond the fixed modular-family equivalence of C1035. Let the number variables specify a largest coordinate index r and a row count m. The input string is a literal dense coefficient-slot array with three possible monomial slots in each row; a slot is either empty or contains one pair of coordinate indices. The coefficient address is ((3k+s)(r+1)+i)(r+1)+j. Its old-language well-formedness test forbids two distinct pairs in the same slot. A vector witness has chart coordinate zero equal to one, a separate final marker and explicit length bound. The vector verifier requires the XOR of the three evaluated product slots to vanish in each actual row.

The rank-only counterpart is a single dense marked symmetric normalized outer-product matrix. It has a separate final marker and chart bit one; for each i,j≤r, the bit at i(r+1)+j equals the AND of the two first-row bits. Instead of multiplying source vector bits the literal row formula reads the matrix entry directly. Actual bounded comprehension in bare V⁰ constructs the full outer-product rectangle from a supplied valid vector and, conversely, constructs the marked vector from the first row of a supplied valid matrix. Verified C1035 general rectangle uniqueness and in-bounds arithmetic suffice. All three row slots respect the bit correspondence exactly.

The actual old-language FullFormula equivalence rankOnly_iff_vectorOnly therefore holds in **every model of bare V⁰** at every supplied numerical/string environment, not merely in ordinary finite mathematics or a canonical computational hull. This is a semantic equivalence of the specific actual formulas. No rank oracle, factor witness, additional matrix existence axiom, or stronger witness closure is assumed.

The same result holds for formulas with an actual sparse input predicate: rowWidth forbids four distinct coordinates occurring in a row; coordinateDegree forbids four distinct rows containing one coordinate. The coefficient-slot condition bounds monomial count. These are literal bounded-number formulas referring only to the input, with no extra strings; sparseRankOnly_iff_sparseVectorOnly checks their transport. This is not a proof that every sparse system has a point.

For standard finite data the actual coefficientWord serializer enumerates all dense addresses and emits exactly the genuine unit coefficient bits plus one separate marker. Lean verifies address injectivity, bounds, exact length and bits, and the ordinary literal old-language row verifier agrees precisely with the finite source quadrics on every marked vectorWord. The matching chart layout is checked. The serializer has polynomial output size in explicitly charged m,d even though a sparse list encoding could be shorter. A full old-language implementation of the complete finite compiler from PLS instances, including all allocation and incidence bounds, is still a separate task.

## 2. Actual global source circuit, normalization allocation, and chart exclusion

The typed finite Program has n inputs and k gates; each gate can reference inputs or strictly earlier gate outputs only. The gate syntax covers zero, chart-one, copy, negation, XOR and AND. A well-founded actual evaluator and generated homogeneous rows have exact semantics; n input chart guards and k gate rows are emitted. Every true-chart assignment has exactly one complete nonzero circuit valuation for its chosen input. Conversely any nonzero point must have chart one: if chart zero, input guards and topological induction force every wire zero.

The global comparator/mux allocator adjoins exactly two initial-state wires, nine wires per cost bit w, and four mux wires per input bit n, using disjoint actual typed tags. Every emitted comparator/mux row uses actual allocated coordinates, including shared compare-output selector and fixed-output equality with the original state bit. Source variable count is exactly 1+n+k+2+9w+4n and source row count exactly n+k+2+9w+5n. The wire list is executable, nodup and exhaustive; wireIndex and wireAt are inverse. The actual row array is consequently Fin-indexed and passed directly to the C1078 deduplicated sparse point compiler.

The chart-to-one proof extends across this whole allocated normalization system, not just the base circuit: if the chart is zero all comparator initialization bits, comparison-chain auxiliary wires and mux wires vanish by the actual homogeneous local equations. Thus every nonzero global point lies in the intended chart.

The actual source row satisfaction yields a local optimum of the actual base circuit's neighbour and cost functions, provided only the explicit semantic interface that its supplied candidate-cost wires compute current cost at the actual candidate. The actual sparse rank-only matrix witness, projected by its diagonal and inverse wire indexing, yields that same genuine local optimum (global_rank_optimum); the simultaneous ≤3 row support, monomial count and coordinate equation incidence constraints are verified (global_row_incidence).

This verifies the global allocation, indexing, chart-to-one and soundness direction, but does not assert a complete explicit global witness extension for every local optimum. The local C1078 fresh block extension proofs are available; the global suffix-assignment assembly and the literal compiler composing the source N and C programs into the candidate-cost readout remain open. The functional composition correctness premise is openly retained. There is no unproved claim of unconditional PLS hardness, P≠NP, a full internal T₂¹ theorem, or independence for this family. The V⁰ vector/rank equivalence is separately exact; transferring an independence or totality theorem from an actual PLS source requires the still-missing internal reduction and model argument.

## Verified inventory

Pinned Lean 4.26.0 / Mathlib 4.26.0, 10 new compiled modules and 55 named theorems:
- PaperIVBalanced1079 (4): literal vector/matrix layouts, model-level extraction and construction.
- PaperIVBalancedRows1079 (5): actual row checker semantics, row agreement, FullFormula equivalence.
- PaperIVBalancedSparse1079 (2): actual sparse input layout and same FullFormula equivalence.
- PaperIVBalancedEncoding1079 (7): injective addresses, exact dense serialization and marker.
- PaperIVBalancedStandard1079 (5): direct ordinary row, slot, vector and layout semantics.
- PaperIVBalancedCircuit1079 (9): globally typed acyclic circuit, evaluator, unique extension and chart.
- PaperIVBalancedAllocation1079 (7): actual disjoint normalization-tail rows and cost-coherent optimum extraction.
- PaperIVBalancedChart1079 (6): entire allocated chart-zero implies every wire zero, nonzero implies true chart and local optimum.
- PaperIVBalancedIndex1079 (8): explicit exhaustive nodup wire enumeration, exact size, index inverse and actual Fin-indexed source.
- PaperIVBalancedRank1079 (2): actual sparse rank-only point local-optimum extraction and simultaneous sparsity.

See PAPER_IV_BALANCED_AXIOMS_1079.txt and PAPER_IV_BALANCED_1079_SHA256SUMS.txt. This work builds on C1035, G1025, and G1077–G1078. Primary PLS and bounded-arithmetic context: Johnson–Papadimitriou–Yannakakis JCSS 1988 ([DOI](https://doi.org/10.1016/0022-0000(88)90046-3)); Buss–Krajíček PLMS 1994 ([DOI](https://doi.org/10.1112/plms/s3-69.1.1)). No external novelty or publication claim without independent review.
