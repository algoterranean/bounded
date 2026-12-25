# D · Cycle 5 · Seed-dependent output and consistent short replies

Revision 1. Proposed mathematical results for L and PI review. Dependencies are M0 and the v1 encoding in [the paper, §01](../../Geometry_and_Independence.tex). All quantifiers are standard. Fix **any** positive integer k. A legal reply to a valid e is a W₂ pair of length at most b(e) = (|e|+2)^k. Population means every valid e has at least one legal reply. There is no assumed FP choice function.

## D5 · A lower bound on pieces of a seed-dependent dictionary

**Claim.** Assume P ≠ NP and population. For **every** pair of FP maps producing a polynomial list of valid tables E(X) and a polynomial list of binary words B(X), and **every** integer d ≥ 1, there exist arbitrarily long satisfiable formulas F of length n with the following properties. Put T = (n+2)^d and form X from T disjoint, consecutively renamed copies of F.

1. Every table in E(X) fails on F. There is **one consistent choice** of legal replies to all those tables with each reply of length at most 3n+1.
2. Every satisfying assignment to X requires at least T pieces if expressed by concatenating substrings of words in B(X), allowing arbitrary positions, order and repetition. We always include the words 0 and 1.

The negation under the hypotheses requires some maps, d and a threshold beyond which every satisfiable F violates at least one item. Neither the satisfiable seeds nor the replies are asserted efficiently findable.

**Proof.** Write M for the greatest variable index in F. For n positive and F satisfiable we have M ≥ 1, since an empty clause is false and the empty conjunction takes zero bits. Copy j, for 0 ≤ j < T, adds jM to every literal index. The length N of X is nT + 3LM T(T−1)/2 for L literal occurrences, so N+1 ≤ 4(n+2)²T². Exact assignment length TM gives T consecutive M-bit blocks, each satisfying F in the original numbering. This remains true with unused indices.

For arbitrarily large satisfiable F, **simultaneously** no listed table succeeds on F and no length-M substring of any listed word satisfies F. Otherwise the union of these two uniform polynomial families of candidate assignments would cover every sufficiently large yes instance. Each candidate can be verified in polynomial time, false positives are impossible and finitely many exceptions can be hardwired. That implies SAT in P, contrary to separation. The v1 completeness step uses [Cook, Theorem 1, opening construction](https://www.inf.unibz.it/~calvanese/teaching/11-12-tc/material/cook-1971-NP-completeness-of-SAT.pdf) giving a polynomial CNF map, followed by dense renaming and polynomial unary recoding.

Fix such an F and any satisfying a. Whenever b(e) ≥ 3n+1 choose the very same pair ⟨F,a⟩, legal because its length is 2n+1+M ≤ 3n+1. For a smaller window choose its shortlex least legal reply by population. Identical tables get identical replies. This finite prescription extends to a total legal choice by taking least replies elsewhere. Finally fewer than T pieces give fewer than T internal joins. At least one of the T blocks has no join strictly inside, so an entire assignment of F occurs in a dictionary word, a contradiction. In fact every block needs an interior join.

### Consequence for R_k and adaptive protocols

Under P ≠ NP the following restricted R_k exists **iff** a valid code has an empty k-window. Allow arbitrary FP seed-dependent decoding. Require some fixed 0 < δ ≤ 1/2, monotone polynomial p and FP dictionary B(X) such that each successful decoded output on a legal reply y can be represented in at most

    p(|y|+1) (N+1)^(1/2−δ) pieces.

It suffices to impose this only at a good index on each yes seed. The dictionary may depend on the index by taking the union over the polynomial list. There is no bound here on decoded length beyond ordinary FP, and the decomposition need not be supplied. A negation requires a separation world where exactly one side of the equivalence holds.

Indeed an empty window gives the constant vacuous reduction. Otherwise choose integer d with 2δd > deg p + 1−2δ. On the simultaneous short replies in D5 the piece bound is O((n+2)^(deg p+1−2δ) T^(1−2δ)) = o(T). Every index therefore decodes incorrectly, including the putative good one. This contains [D-P](seed.md) via one-bit pieces. It also allows long seed-generated templates with polynomially many edits in reply length, since r insertions, deletions or substitutions leave at most 2r+1 pieces including inserted bits. To allow the piece bound only for |y| ≤ N^ε, for any fixed ε > 0, further increase d so dε > 1.

The same equivalence holds for a polynomial-clock protocol that must succeed on all consistent legal oracles on yes seeds, provided all possible queries lie in an FP-listed polynomial menu E(X) and the **final** output obeys the displayed bound with |y| replaced by the largest reply length (zero for no queries). Precommit to the consistent choice from D5. Whatever the adaptive order or number of repeats, the maximum stays below 3n+2 and no valid terminal assignment meets the bound. The negative direction here is one losing legal history, not a claim about any particular FP selector. The empty-window direction uses a mandatory query to the empty code window.

**Why the exponent matters.** At exponent 1/2 the restriction becomes vacuous up to an FP normalization. For any satisfying answer, zero all unnamed variables. If r distinct indices occur, then 3r(r+1)/2 ≤ N. A dictionary containing 0^(N+1) and 1 expresses the normalized assignment in at most 2r+1 pieces by alternating zero runs and single ones. Thus an unrestricted R_k, if it exists, already gives the endpoint version. This establishes the boundary of this measure, without resolving that endpoint.

## D5-C · Consequence without a decoding or menu bound

For every k, population and R_k imply NP = coNP. The same implication holds for arbitrary deterministic polynomial-clock adaptive interaction winning on all consistent legal oracles for yes seeds. Negation requires a populated k and such a reduction while NP ≠ coNP. No separation assumption enters this implication.

An unsatisfiability certificate for the list case gives one legal reply per index with all decoded words failing verification. Population guarantees such a certificate on no instances. The good index excludes it on yes instances. In the adaptive case certify a complete rejecting history, checking the query sequence, clock, every window and W₂ test, repeat consistency and final verification failure. Every such history extends to a legal oracle, and population gives a history on no instances. Thus the complement of v1 SAT is in NP. This is the certificate argument of [Megiddo and Papadimitriou, §2, Theorem 2.1, necessary direction](https://theory.stanford.edu/~megiddo/pdf/papadimX.pdf) adapted here to seed-dependent lists and adaptive histories. Their reduction definition differs. The proof above does not import a converse. P ≠ NP alone supplies no known contradiction with this consequence. For a fixed actual selector as in D2 an alternative legal history need not be its history.

## Costs and review

| Resource | Bound and source |
|---|---|
| Construction and layout | Explicit X of N bits, polynomial in n for each fixed d. Both menu and dictionary are generated before any replies. |
| Tables and clocks | Total listed bits polynomial in N, q ≤ m per table. Test S₂ externally through (n+2)² inclusive, scanning m bits per simulated transition if needed. No change to native heads or clock. |
| Word checks | At most the total dictionary length many candidate length-M substrings for M ≥ 1. Each verification costs polynomial in n. No enumeration of piece concatenations. |
| Histories | Polynomially many calls of polynomial code length, each reply ≤ (m+2)^k. The D5 choice is existential. D5-C verifies a supplied transcript in polynomial time. No advice, native decoder or recovery estimate enters. |

Proof only. No numerical test establishes the asymptotic claims. From the repository root run `git diff --check -- atg/results/D/` for tracked whitespace changes. Review the TM block alignment, simultaneous quantifier over menus, repeated queries, exponent inequality and endpoint normalization. Next test whether D5 can cover adaptive protocols with no FP-enumerable query menu. The first query with no short legal answer would itself succeed on F, but its code may depend on an inaccessible reply prefix. [L3b](../L/delta.md) compresses interaction in the opposite direction, where the target is a failure of one fixed table. It does not supply that prefix. Neither NoRef₂ nor unrestricted D1 is settled here.
