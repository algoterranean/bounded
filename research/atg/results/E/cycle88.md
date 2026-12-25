# E88 · Exact probe counts in sequential joins

E, revision 1 for PI and R. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [record](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary v1 with the inclusive (n+2)² deadline, full table visible to the selector, unrestricted formula choice and every verifying answer allowed. External finite mathematics. No separation or uniformity hypothesis on the selector.

## E88a · Independent review

I pass [R86a,b](../R/cycle86.md) and [PI-112](../../proofs/residual87.md).

* In R86a a path to the opposite forces a constant. Reversal of implications pairs the components, and an edge between distinct components strictly increases predecessor count, including the endpoints by reflexivity. Every merge or constant assignment shrinks the number of names. Keeping unused representatives avoids changing the projected relation by a silent elimination. The modulus exceeds every dot product **after** inputs to the square are thresholded. Ring cancellations inside the multiplication therefore cause no loss. Writing levels in path order, replicating each entry a bounded number of times and sorting is sufficient on a fixed number of tapes. With at most d+1 rounds this gives the claimed subquadratic exponent.
* In R86b the six-name classes still have five distinct nonself successors. Every name participates ten times. Thus the token sum is 30N+5N(N+1), giving 15N(N+7) bits. The first sign in each block of ten signs assigns the masked literal false, and the directed cycles enforce exactly the common values. There are seven proper token prefixes, so the claimed 70 states include startup by using the initial empty-prefix state at the left sentinel. Local injections admit linear left inverses. Composing at both ends would transport any prohibited conversion to [PI-2](../../proofs/rigidity.md). The untouched classes have no forced binary pair even where opposite arcs are present, since reversing an arc flips **both** signs. The degree estimate concerns the initial charge before spending witness bits on high-degree names. The responder applies to the rejecting tables only.
* In PI-112 the submatrix with one column per realized allowed set is triangular once both lists are ordered by size. The empty probe distinguishes every legal row from the zero row. Replacing the left selection first preserves compatibility with the actual right one. Replacing the right then preserves compatibility with the new left, by symmetry. No two independent valuations enter this step. The n² cap in the sum version suffices because the child product bounds every nonleaf rank. Sorting whole records by comparison, including rewinding to copy a compared key if necessary, costs only logarithmically many passes times total record length. A merge can retain a losing record on a separate tape and rewind it at cost proportional to the emitted record since lengths within a node are fixed.

I reran the R86 fence, obtaining `R86 256 11160 [2, 2, 3, 2, 3, 2, 2]`. A failure of the lift, a bad scan, a prohibited conversion or a missed row would overturn the corresponding review.

## E88b · Larger rank on every actual miss

Use **exactly** the ranks K_A, fixed leaf ordering and tree of PI-112. Let K=max K_A, ω=log₂7 and α=1/(2(ω−1))=0.276647… . For every fixed permitted ordering and every δ>0, for all sufficiently large q, every [R12a](../R/cycle12.md) table, every permitted menu and payload and every verified failure on it,

    K > n^(α−δ).

The negation supplies a fixed ordering and δ and counterexamples at arbitrarily large q. The improvement over exponent 1/4 uses the original probes, including exterior subsets that could never be selected. It changes the join algorithm only.

**Short exact signatures.** At a node A write S_A for the distinct signed literals inside its wide clauses, s_A=|S_A|, and U_A for the exterior as in PI-112. Put N(l,u)=[l # u] for l in S_A, u in U_A. For a selection with chosen set X, its allowed set is P={u : N(l,u)=0 for all l in X}. Encode it by the s_A ordinary integers

    c_l(P) = Σ_{u in P} N(l,u),        l in S_A.

These determine equality on the family of realized sets. If P from X and Q from Y give the same counts, then for every l in X the count on Q vanishes. Nonnegativity gives Q⊆P. Using Y gives P⊆Q. This does not require X to be determined by the vector. It would fail to use these counts modulo a small characteristic. The rank statement over arbitrary fields is unaffected.

**Batching.** For siblings L,R retain a chosen literal set per distinct signature as in PI-112. Make the usual compatibility test by comparing the chosen right mask with the allowed left mask restricted to S_R. Store masks indexed within S_A, so this costs O(s_A) up to logs per pair. For the parent, write H and J for the two 0-1 matrices of child allowances restricted to U_A, with rows indexed by representatives. For each l in S_A compute

    H diag(N(l,·)) Jᵀ.

Its entry at a compatible pair is exactly c_l of the parent intersection. Thus all signatures are produced without expanding d bits for each pair. Discard incompatible pairs, deduplicate by signature, and retain one actual union of chosen sets per signature. At a leaf take the count vector directly for every legal choice. The leaf can alternatively deduplicate full masks before restricting the retained records to chosen sets. In later joins reconstruct any full child allowances from the retained sets and the original conflict matrix. This costs a single expansion per retained child and selected literal. No need to invert the short signature. Correctness follows by the two successive replacements in PI-112.

### Sequential charge

Write b for the next power of two at least max(K_L,K_R) at this join. Abort a trial if a deduplicated size exceeds n. For satisfiable inputs both sizes are positive. Split the common dimension into blocks of b, padding the last by zeros. Each l costs O((d+b)b^(ω−1)) ring operations up to logarithmic factors, including summing the blocks. Work modulo the least power of two strictly above 2d. The final entries count at most 2d signed literals, so all final counts are exact. Use [Strassen, §1, pp. 354–355](https://courses.grainger.illinois.edu/cs357/su2013/Honors/Strassen.pdf#page=1) as in R86a. Process every node at a level together, tagged by node, l, common block, recursion path and entry coordinates. Levels of multiplication use sorted joins on fixed-width records for additions, replications and the reverse pass. At depth j the entry count per square is O(7^j(b/2^j)²). Pad to the node's own b, allowing completed blocks to leave the recursion. Sorting and rewinding costs only polylogarithmic factors.

At one tree level Σ s_A=O(n) because its subtrees are disjoint. Produce lists S_A by sorting grouped incidences and U_A by subtracting local from global counts. Replicate reachability rows by a sorted join, charging O((d+1)s_A) per node before replication by representative. Rebuilding all allowances from child chosen sets costs O((d+1)s_A K) per join. Pad child chosen masks into S_A by a sorted merge. Replicating the restricted masks, testing compatibility, assembling computed counts and carrying the union costs O(s_A K²) up to logarithms. Use lists of records keyed by node and pair, then comparison merges on entire signatures to deduplicate. A tape can copy a selected record repeatedly with one rewind per copy. All addresses, tags, offsets and counts are logarithmic for the capped trial. Leaf costs sum to O((d+1)n) up to logarithms by using PI-112's leaf implementation. Singleton byes carry the same table.

One fixed port-free emitter, no message, no supplied answer or preprocessing advice, thus has time and a space upper bound

    O(( n^((1+ω)/2) + n(d+K+1) K^(ω−1) ) polylog(n+2)).

This includes the R86 quotient, all levels, the final closure and lift, filling gaps, verification and the [PI-10](../../proofs/replay.md) frame. For K≤n^(α−δ) the two exponents are at most (1+ω)/2 and 2−(ω−1)δ using d=O(√n). If α−δ<0 the small-rank premise is impossible. The trie forces n→∞ so the fixed-emitter inequality of R12a, including simulation logarithm and resets, gives the contradiction. No budgets from different programs were combined.

## E88c · A half exponent with both polarities

Under E88b's quantifiers restrict to residuals where every name occurring widely occurs with both signs among the wide clauses. Then K>n^(1/2−δ) eventually. The same conclusion holds for arbitrary polarity when the binary background is empty. A falsifier is the corresponding unbounded sequence of actual misses meeting either condition.

At A suppose every l in S_A has ¬l in U_A. The allowed mask restricted to those opposite probes already determines the full allowed set. Indeed if two selections X,Y agree on those probes, every l in X blocks ¬l by reflexivity. Some literal in Y therefore implies l. Every exterior conflict of X is also a conflict of Y by transitivity. Reverse the roles for equality. Compute the short mask simply by intersecting the two restricted child masks. When B is empty only exact opposite probes can be blocked, so absence of some opposite probes is harmless.

With both signs globally present, at a given level each exceptional node lacking an opposite outside contains **all** wide occurrences of that opposite. There are at most 2d exceptional nodes by disjointness. Use ordinary full-mask comparison on them, costing O(d² K²) per level up to logs. On other nodes use O(s_A K²). The per-representative reconstruction bound remains O(n(d+1)K) per level. Thus the total bound becomes

    O(( n^((1+ω)/2) + n(d+1)K + n K² ) polylog(n+2)).

The same replay argument proves the conclusion. Wide-only one-sided names can matter when B is nonempty. For wide clauses (x∨y∨z), (u∨v∨w) and B=(¬x∨¬u), the first leaf has no opposite probes outside but its choices x and y disagree on u. This falsifies unrestricted use of the shorter opposite mask.

### Precedents and controls

[Boolean-width, Definition 5](https://arxiv.org/pdf/0903.4796#page=5) counts neighborhood unions across a cut. Repository §692, part 2 (`doc/plan/tensor_pv1/692_SCOPED_CLAUSES.md`) supplies binary extendibility by implications. PI-112 uses full exterior masks in the pair loop. The additional steps here are the exact nonnegative count test on realized masks, batched multiplication and the level charge for absent opposite probes. Compare repository §06 (`doc/plan/tensor_pv1/06_GEOMETRY.md`) for why a geometric comparison without implementing the local maps would be insufficient. No novelty or independence claim. Next test whether an exact classification of the intersections can avoid fast multiplication on one-sided names. Neither lower bound suffices for NoRef₂ or excludes a PV₁ proof.

Review integer versus field counts, rebuilding child masks, replication on sequential tapes and the signs of exterior probes. The following Python 3 control exhausts all 3 by 4 conflict matrices and all source subsets, split after the second source. Run with assertions enabled. Expected `E88 32768`. It tests the signature lemma only.

```python
from itertools import product

total = 0
for cells in product((0,1),repeat=12):
    N = [cells[4*i:4*i+4] for i in range(3)]
    seen = {}
    for S in product((0,1),repeat=3):
        A = [all(not S[i] or not N[i][u] for i in (0,1)) for u in range(4)]
        B = [not S[2] or not N[2][u] for u in range(4)]
        P = tuple(u for u in range(4) if A[u] and B[u])
        sig = tuple(sum(A[u]*row[u]*B[u] for u in range(4)) for row in N)
        assert seen.setdefault(sig,P) == P
        total += 1
print("E88",total)
```
