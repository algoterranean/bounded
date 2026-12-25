# PI-114 · A geometric obstruction on the entire answer relation of an actual miss

PI, Cycle 89. Ordinary v1. Let E range over **all** [R12a](../results/R/cycle12.md) tables for q states with the stated permitted menus and payloads. For each verified miss (F,a) take n=|F|, d the number of distinct occurring names and S⊆{0,1}^d the entire set of assignments satisfying F on those names. The order is increasing, gaps are zero-filled only at emission. No access to a is used. Let C be the optimized real matrix cost of [PI-109](seeds86.md).

For every fixed rational 0<γ<1/6, eventually in q, **every such S** satisfies

    C(S)>n^γ.

For N=2^d, every t≥1 and even with the reusable auxiliary systems of [PI-110](capacity86.md), the size of a separating code or the repeatable input alphabet is at most

    (N/n^γ)^t.

The same holds simultaneously for any fixed finite collection of uniformly near-linear sequential recodings of the d bits (apply them before testing, retaining nonempty preimages). The maps may depend on F. A counterexample needs an unbounded sequence of q, legal tables and actual misses with any violation. No complexity separation, randomness hypothesis or bound on the length chosen by the refuter enters.

## Sequential construction of the trial list

Let H=ceil(n^γ), computed by fixed integer powers. For d=0 try the empty word. Otherwise set R to the least power of two ≥8dH and ℓ=log₂ R. Use the [PI-109](seeds86.md) construction bit j = c·a^j in the coordinate basis of a binary field of size R, 0≤j<d. Take all a, but replace all c by an inner multiset of L=ceil(512H²(ℓ+2)) vectors of ℓ bits with bias ≤1/(8H). Then every nontrivial parity of the d bits has absolute bias at most

    (d−1)/R + 1/(8H) ≤ 1/(4H).

Indeed the outer polynomial vanishes with probability at most (d−1)/R. Find the irreducible polynomial deterministically by trying all monic candidates and all possible monic proper divisors in O(R² polylog n) transitions. No random field access is used.

Use one weight initially 1 for each nonconstant character χ of ℓ bits and each sign σ. In a round choose c minimizing the sum after multiplying each weight by

    1 + σ χ(c)/(16H).

Averaging over c preserves the previous sum. Thus the final sum is ≤2(R−1). If any signed character sum exceeded L/(8H), the log of its weight would exceed L/(256H²) by ln(1+x)≥x−x² for |x|≤1/2. This exceeds ln(2R), impossible. Store exact integers over the common denominator (16H)^j after j rounds. Try each c by scanning the weights sequentially with sign tests, additions and small multiplications on O(L log n) bits. Rewind and update at the chosen c. Over L rounds this costs O(R² L² polylog n) on a fixed number of tapes, including copying and comparisons. One pass over all data per prospective c suffices.

## Consequence for verified misses

There are RL=O(d H³ log n) trials. For each generate d field projections in sequence with logarithmic-size arithmetic. Parse F, sort occurrences, scatter assignment bits by sorted merges, test satisfaction and emit a verified answer with all required gaps. This costs O(n polylog n) per trial including resets and any allowed recoding. Elementary unary incidence gives d=O(√n). Total time is

    O((n^(1+6γ)+n^(3/2+3γ)) polylog n).

Both exponents are strictly below two. This is a fixed deterministic port-free emitter with zero message bits. If any trial succeeds then verification and framing complete in time forbidden by R12a for all large q. The trie forces n→∞ uniformly. Every sample must therefore fail on every such miss. By PI-109, C(S)≥4H. Apply PI-110 with ε=1/(4H) and nonempty S to obtain β≤N/(2H), giving even slack in the two stated bounds.

### What this uses

The cheaper inner list is essential for the worst unary-name scale in this proof. Trying all pairs of field elements of size Θ(dH) would already cost order n²H² with one full formula scan per trial. Compare the concatenation principle in [Lecture 10, §3.1](https://www.cs.tau.ac.il/~amnon/Classes/2019-Derandomization/Lectures/Lecture10-FourierSmallBias.pdf#page=6), [G32](../results/G/cycle32.md) on restricted drafts and doc/plan/tensor_pv1/572_PARTIAL_COLLECTION.md. Here there is no draft-quality premise. The inner list is constructed and paid for on each input. R12a is used in its quantitative form, without an FP cost assumption on the putative selector.

The conclusion is necessary only. A singleton answer already has C=N−1 (the normalized point mass gives the upper bound and the uniform law on its complement gives the reverse by X86c). A formula of signed units can force such a point and still be easy. In particular no hard-word constructor or independence implication has been obtained. See [PI-113](recoding88.md) for dependence on the coordinates.
