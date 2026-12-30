# R2705: arbitrary exterior finite coordinate normalization

This extends actual checked R2697 graph/source swaps, not a new proof of
P-vs-NP independence. The source uses the exact original pinned Oliveira
candidate (9dcae6190db06a0a02c00733ce833d3fbb44f746), Lean 4.37.0, and
R2689/R2697 modules. Each swap is the prior formed LPV gate-preserving
transformation of the original Board. 

## Main mathematical statement

For every fixed external degree ℓ there exists a standard threshold N.
Work in an arbitrary VPVModel. Let m≤n, m≥N, and J be the original valid
monotone binary Board with gate count ≤m^ℓ. Take any externally finite
list of valid distinct vertices X of this internal graph, with equally
long list Y of distinct vertices in the suffix [m,n). There is a simple
graph on n which refutes J for CLIQUE of size max(2,ℓ)+1, and every edge
touching X is false.

The proof uses actual source-row transpositions, not an assumption that
arbitrary source labels can be permuted. A list of swaps maps X to Y.
Move the first original vertex to the first target, transform the
remaining original vertices, and recurse excluding the first target.
Distinctness means no remaining vertex maps to the first target. Later
moves preserve already occupied targets. Because the list is externally
finite this recursion is metatheoretic; the individual paid swaps are
real native transformations. Transform the Board forward with the list,
preserving its exact Net and validity. Apply original prefix_lower to the
transformed Board, obtaining a refuting graph padded by isolated
vertices, then transform the graph backward. Every graph edge in this
reverse transformation is exactly its image under the forward
permutation. Clique truth is preserved by actual witness transport;
Board behavior is preserved by the source bit banks. The proof uses
coordinatewise equivalence, so need not presume arbitrary graph words
are extensionally equal outside legal edge coordinates.

For a fixed deterministic ordinary query tree using literal-edge tests,
its all-zero path is determined in advance. Put one endpoint of each
queried edge into X (or both, for convenience), deduplicate externally,
and choose Y of equal length in the suffix. The theorem refutes the
selected monotone leaf while preserving that entire all-zero path.
If at most t literal-edge tests occur, one chosen endpoint per query
requires at most t isolated positions; previous both-endpoint estimate
required at most 2t. For t≤n/2, m≥n/2, a leaf with ≤n^ℓ gates has ≤m^(ℓ+1)
gates for m≥2^ℓ, since n≤2m. Use degree ℓ+1 and its corresponding fixed
clique size. This quantifies precisely the improvement for literal edge
queries. More sharply, the relevant cost is the vertex-cover number
of the queried-edge graph (an external finite cover suffices), not
path length: even all edges touching one vertex are forced zero with one
isolated position. The conclusion quantifies over all internal vertex
pairs touching the cover, not only the finitely listed query edges.
A represented table of possibly nonstandard length is therefore also
covered if every listed pair meets this exterior finite cover. The claim does not cover computed graph predicates, arbitrary
decision oracles, or input-dependent arbitrary arithmetic/tensor source
operations.

## Scope

External finite list induction (including any standard fixed number of
queries) is not one internal induction over a possibly nonstandard
permutation length. R2697 literal single-swap witness theorem remains
unchanged. No new object-PV derivation of the arbitrary internal
permutation, no uniform solver for arbitrary query descriptions, no
Oliveira 5.8 resolution, and no independence implication. 

## Exact replay and audit

All three modules independently compile against the actual warm original
pinned candidate and the previously checked R2689/R2697 dependencies.
`FiniteSwap2705.lean`: 12 principal checks (2 free, 10 ordinary axioms).
`Allocate2705.lean`: 3 principal checks, actual allocation and query refuter.
`Uniform2705.lean`: 2 principal checks, uniform threshold N across all
models and legal exterior lists. Total 17, 2 free; no sorryAx, no new
nonstandard axioms, all exit 0. Deprecated if_neg warning is harmless.
Controls use exact finite permutations, source clique-bit and witness
count preservation on 20,193 finite allocations, 550 graph transports,
6,600 source ports. They are finite ordinary controls, not an additional
proof of feasibility.
