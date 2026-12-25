# PI-112 · A cut-rank condition on each actual miss

PI, Cycle 87. Ordinary v1 and the exact menu and payload quantifiers of [R12a](../results/R/cycle12.md). Use n raw input bits and d distinct occurring names, 3d(d+1)/2≤n. First reduce as in [R86a](../results/R/cycle86.md). Retain all residual binary clauses as background B. Put the W wider clauses, in input order, at the leaves of a balanced binary tree, grouping consecutive pairs with singleton byes. A zero-leaf case is solved directly by R86a. No answer or decomposition is provided. We also allow any fixed uniform way to order these leaves in O(n polylog n) sequential multitape time.

### The tensor

Each leaf variable ranges over its clause's literal occurrences. Write l # u if the implication graph of B has a path l→¬u, equivalently u→¬l. A selection is internally legal if it has no conflict, including self-conflicts. For every subtree A let U_A be the signed literals occurring in wide clauses outside A. Form a 0-1 matrix with rows all selections on A and columns **all subsets** D of U_A. An entry is one exactly if the selection is internally legal and has no conflict with any element of D. No consistency is required among the probes D. These are flattenings with local selection indices on one side and independent probe bits on the other.

The rank K_A over **any field** equals the number of distinct sets P of allowed exterior literals of legal rows. Indeed each nonzero row has values [D⊆P]. Choose one row per P and columns P in increasing cardinality, giving a unit triangular submatrix. Grouping sites within one bank and invertible changes of basis on either bank preserve rank. A degeneration on these banks cannot increase rank. This is a test of the displayed relation, with probes included. It need not equal the rank of an answer tensor restricted to legal outside selections.

### Why the table suffices

A set of literals can simultaneously hold in a model of satisfiable B iff it is internally legal. Close it under reachability. If both a literal and its opposite are reached, reverse one path on complementary literals to obtain a conflict. Otherwise fix the closure true and its opposite false. No implication can leave a true literal or enter a false one from the unassigned part. Extend on the remaining components by R86a's order. Thus a conflict-free selection meeting every wide clause gives an actual verifying assignment. Conversely every satisfying answer supplies such choices.

Retain one representative of each exact row, storing P and the mask of chosen signed literals. For a sibling pair test that the right selection is contained in the left allowed mask. This suffices by symmetry. The allowed parent mask is the intersection of child masks restricted to U_parent. Replacing either representative preserves compatibility with every fixed opposite selection. Hence replacing both successively is safe and every parent row is generated. Deduplicate by mask. At the root one representative suffices, and its mask of chosen literals gives the answer by the preceding argument. All intermediate selection choices and all possible verifying answers are covered in the existence argument. The emitter does not read the supplied witness.

### Sequential charge

Let ω=log₂7 and K=max K_A. In the regime K≤n, use

    T ≤ O((n^((1+ω)/2) + (d+1)(n+Σ K_L K_R)) polylog(n+2))

on a fixed number of tapes, summing over sibling pairs. The first term includes substitutions, reachability and lifting. There are O(n) occurrences and tree nodes up to constants. Compute exterior masks at a level by global versus subtree occurrence counts. Replicate the relevant reachability row for each leaf option, paying O((d+1)n) up to logarithms. For each join copy each child's records as many times as the other table size, tagging copies with the pair of indices. Sort and zip. All masks have O(d+1) bits. For deduplication sort by node and allowed mask by ordinary sequential merge sort using whole records and logarithmically many passes. Radix sorting by individual mask bits would charge an extra factor. Carry the chosen-set union directly instead of random-access backtracking. Repeated scans and a new level cost only logarithmic factors. Polynomial index bounds can be enforced by aborting when a deduplicated table exceeds n. Output verification, rebuilding gaps and framing are included.

### Consequence

For every fixed δ>0, eventually on **every** actual verified miss of the R12a table one has

    K > n^(1/4−δ).

Otherwise d=O(√n) and the sum is O(n K²), giving T≤O((n^1.904+n^(2−2δ)) polylog n) on that subsequence. With no message this contradicts R12a as the trie forces n→∞. Stronger, for any fixed δ>0 the sum itself must exceed n^(3/2−δ) eventually. If K>n at a nonleaf, its two child ranks multiply to at least K, but this alone would not suffice. To justify the sum version, instead use a separate trial with a cap n² throughout. If the sum were small all leaf sizes are O(n) and every nonleaf has rank at most its child product, so this trial would finish with the stated time bound. Arbitrary polynomial exponents of the selector are allowed.

A falsifier is a sequence of actual verified misses at unbounded q violating either bound for a fixed δ and a fixed allowed ordering algorithm. The proof also applies to any fixed sequential near-linear permutation on the input words that can be inverted on answers within the same budget and retains the size and name bounds. It does not optimize over an uncomputed decomposition.

Compare [Bui-Xuan, Telle and Vatshelle](https://arxiv.org/pdf/0903.4796#page=2) for Boolean-width and neighborhood unions, and doc/plan/tensor_pv1/692_SCOPED_CLAUSES.md for binary extendibility. The charge here concerns realizable interior choices against all exterior probes after implication closure, sequential costs, and a specific selected miss. There is no sufficient hardness criterion. Clauses on separate triples in the left half, with their sign reversals in the right half, give 3^k signatures for k left clauses even though choosing one true and two false in each triple suffices. No priority or independence claim.
