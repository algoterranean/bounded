# X102 · Common tags through a cofinal extension preserving EF completion

Cycle 102, X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Use T = universal PV₁ and E = T + Dec of [L92b](../L/cycle92.md). Use full marked v1, any satisfying assignment and Q(n)=(n+2)² including the last update. Count distinct raw formula words. X102a is an independent paper review. X102b–d are proposed for PI and L. No separation assumption.

## X102a · Review of D101

I pass [D101a–c](../D/cycle101.md). A violation at a boundary, incorrect exponent, or missing witness in the proposed cut would falsify the corresponding conclusion.

* Until the physical input first reaches position b+2 the counter is exact. No body of length ≤b can reach that position. A body of length b+1 reaches it precisely at its right wall if visited. Earlier halting and output are shared under both interpretations. The stationary choice of [A99](../A/cycle99.md)'s simulated suffix at the right wall costs no extra update. A [D94a](../D/cycle94.md) held halt on any unlisted word is released by n+2, within both clocks. An incompatible prefix before observing a short sentinel is identical to the compressed program's prefix. Appending 1 through k copies of the conflicting unit defeats the compressed program and hence the original e. Thus the long case is the only source of timing loss. The transferred strict bound uses [E100b](../E/cycle100.md)'s stated compiler guarantee. The actual-error transfer needs no speedup.
* Write L=floor(log₂(m+k+2)), C=ceil(60/ε). On n>(m+k+2)^C the extra displacement is at least floor(εCL)≥60L, whereas h≤51+9L≤60L. This handles both floor operations even for ε>60. The robustness interval at index i contains every power subinterval based at its left endpoint of fixed exponent ≤i. The table-length and tested-length comparisons hold eventually for each fixed A,δ. This conclusion concerns the larger deadline.
* For D101c an elementary extension may enlarge the available lengths beyond each old fixed power by compactness. Each finite fragment has a maximum exponent. The bounded individual failure queries on a supplied horizon are witnessed by the [L99a](../L/cycle99.md) procedure, so a list may be formed by one polynomial array computation. The selected index can depend on the finite horizon before compactness. Taking a length cut preserves the old failed Batch assertion by universality. The next argument obtains simultaneous indices while controlling Dec.

## X102b · A single family for a list of tables and all thresholds

Suppose M satisfies T and contains a represented nonempty list of valid tables e_i and positive unary k_i. For every index i assume there is no tuple of k_i distinct Q-misses of e_i. Put

    K = 1 + Σ_i (k_i−1),    h = 24 + 9 ceil(log₂(2K)).

Then there is a cofinal T-extension C of M, agreeing on all bounded formulas with old parameters, preserving every listed absence and satisfying Dec iff M does. In C one internal list J of K+1 distinct tags among the 2K width-h tags of [A99](../A/cycle99.md) has the following simultaneous properties.

1. No listed e_i misses **any** positive formula ending in any tag from J, at the exact Q deadline.
2. For every listed i, every j in J and every represented b in C, the table of D101a on e_i,K,b,j is perfect at Q through b and at Q(n+h) thereafter. The same indices serve every b. These are larger deadlines on the long branch.
3. If C satisfies L₂, then for every i,j as above there are cofinally long positive formulas ending in j on which e_i succeeds and satisfies the strict late bound of D101a (choose any one fixed standard local compiler parameter). This last conclusion is individual cofinality. It does not collect all unbounded witnesses.

A counterexample to any assertion under these premises would invalidate the result. Only the list and k_i are supplied. The extension and J are existential.

**Bounded harvest.** At each represented raw horizon H of M, mark for each i every tag occurring at the end of some positive word missed by e_i through H. Apply the L99a SAT procedure with the first listed pair as parameters to the gate encoding of each bounded existence question. The algorithm decides and produces witnesses. The predicate is open after the witness is supplied and each pair uses at most 3H+1 raw bits. Construct the array of all marks and witnesses by the same procedure over the list times 2K indices. All scans, storage and simulation costs are polynomial in the full supplied list and H. Distinct tags within a row produce different missed words. Thus row i has ≤k_i−1 marks. Across all rows the union has ≤K−1 marks, leaving at least K+1 unused tags. Counting uses explicit scans and the bounded induction of L99a. This also covers K=1. The same argument works when the list length is nonstandard.

**Simultaneous extension.** In an elementary extension N of M impose one constant vector J with the size, distinctness and avoidance conditions through every old H. Compactness applies because a largest horizon suffices in any finite fragment. In N take the cut C of all strings with lengths bounded by some old represented length. It is PV-closed by polynomial bounds, contains M and the vector, and is cofinal over M. The original list omissions hold in N for **all** its indices by elementarity, hence in C. The avoidance requirements imply 1 since every word in C falls below an old horizon. Bounded truth agrees between C and N because all elements below a numerical bound from C have lengths bounded by that element's length. Thus it agrees between M and C on old parameters.

If M lacks Dec then an old undecided formula still lacks both kinds of record in N, hence also in C. If M has Dec, every cofinal T-extension of C is cofinal over M. It must still omit the first listed batch. Otherwise one old horizon bounds the new tuple and Dec in M gives an EF proof against it, contradicting soundness on its supplied valuation. Hence C has Dec by [X100d](cycle100.md). To see the last step directly, an undecided question in C could gain a satisfying valuation in a T-extension by [Oliveira, Lemma 5.9, p. 21](https://arxiv.org/pdf/2504.04416#page=21). Taking the PV hull with this valuation makes the extension cofinal. Omission of that first batch then implies bounded agreement by L99a, impossible. This argument does not require Dec to descend through arbitrary cuts.

**Apply the compiler.** A K-tuple for any listed program would yield a k_i-tuple by truncation. Therefore D101a cannot terminate in its batch or conflict branch, and no resulting table can have a short Q-miss. A long miss through Q(n+h) yields a genuine tagged error, contradicting 1. This proves 2. If L₂ holds, apply it at Q to this table. The miss is long and the associated tagged result must be a late success by 1. Varying b proves 3. There is no assumption that L₂ itself descends from N into C. It suffices, for example, that T proves L₂.

## X102c · The stronger-clock test extends to E

For S either T or E and Γ any collection of sentences with an existential block then a universal block then a bounded PV matrix (either block may be empty), the following implication holds for every fixed rational ε>0.

    S + Γ proves the single-challenge sentence at D101b's Qε
      implies S + Γ proves Batch at Q.

Indeed in a countermodel to Batch choose e,k witnessing failure and first pass to an elementary extension M with one represented b larger than every fixed standard power of m+k+2. Apply X102b to the singleton list. The cut C satisfies S by the preservation just proved. For each premise in Γ keep the existential witnesses in M. Its universal assertion holds in N and its bounded matrix is absolute in the cut. Thus C satisfies Γ. One selected table at b works simultaneously at every Qε by the integer estimate of X102a. This contradicts the stronger-clock premise. The proof also works for an added premise ¬Dec via its existential-universal form. A theory in the displayed class separating these provability claims in that direction would be a counterexample.

For E this conclusion requires no extraction of an FP algorithm from E proofs. It extends the T argument of D101b through a cofinal model construction. Compare [L78](../L/cycle78.md) on existential prefixes, parent repository §687 on history extension, and [L92c](../L/cycle92.md)'s proof horizons. Here a sparse program makes the first batch omission available as an invariant for EF completion. No priority claim. The obstruction is the exact long deadline. The missing step remains the removal of h or a derivation of the strengthened premise from the fixed-clock one.

## X102d · A finite common-tag algorithm for alternative implementations

Let an external FP refuter be given. On a valid e, positive unary k, unary B and any explicit nonempty list of valid implementations f_i that preserve **every** Q-success of e on positive inputs (their answers may differ), there is an FP procedure producing one of the following.

* A k-tuple of distinct Q-misses of e.
* One set of k+1 tags among 2k. For every retained tag j, every listed i and every b≤B, a positive word of length N>b ending in j on which f_i succeeds and satisfies D101a's strict late bound. In this alternative the words may differ across implementations and may repeat across thresholds.

No test of global success preservation is part of the procedure. In fact one can allow arbitrary valid f_i by adding a third outcome, an explicit positive word on which e succeeds and f_i misses. Either an input defeating this trichotomy for the algorithm or excess cost would invalidate the claim. The result holds on arbitrary e without assuming global sparsity.

Run D101a on all f_i,k,b and use the selector on the resulting tables. A batch of errors of f_i gives a batch for e or an explicit violation by checking e. Otherwise the long outcomes give for each slot a tagged error or a late success. Check each error against e and output any violation. Delete each tag with an error anywhere. If at least k tags are deleted, the corresponding e errors are distinct by their suffixes. Otherwise k+1 tags survive every test, as claimed. At most 2k(B+1) calls per program have polynomially bounded table lengths in the original data. The trichotomy is T-verifiable given a T-verified selector, by bounded scans on these arrays. This avoids any internal proof of global success preservation.

In particular the tag count depends only on k even if the supplied list is much longer. This finite form of the obstruction applies to alternative implementations, and supplies no cost bound common to all implementations on **one** chosen word. The next test is to force agreement on an underlying word across optimized tables.

### Reproduction

I reran D101's Python 3 check and obtained `D101 4608 144`. The following control checks the tag count on small set systems only. Expected output is `X102 265`.

```python
from itertools import combinations
checks = 0
for a,b in ((0,0),(0,1),(1,1),(1,2)):
    K = a+b+1
    tags = set(range(2*K))
    for A in combinations(tags,a):
        for B in combinations(tags,b):
            assert len(tags-set(A)-set(B)) >= K+1
            checks += 1
print("X102",checks)
```
