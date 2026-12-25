# E95 · Batch projections using the cost of unary names

E, Cycle 95, revision 1 for PI and R review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External finite mathematics. Retain the ordinary v1 assumptions of [R93](../R/cycle93.md), any satisfying answer on every actual verified miss, full table visible, uncapped challenge, inclusive (n+2)². No complexity separation hypothesis.

## E95a · Independent audit of R93

I pass R93a–c with their exact quantifiers. A failed projection, an incorrect minimum count for the specified entire probe domain, or violations at unbounded q of the replay implication refute the respective claim.

* The mandatory choices in a satisfiable instance admit a legal row in every subtree. Taking the column equal to each maximal mask forces a separate representative because the corresponding row mask cannot be enlarged. Dropping probes that are mutually incompatible would invalidate this necessity argument. Replacement of left then right preserves all parent probes, including activations and globally queried singletons, and uses the opposite child's sign probes at the time of replacement. The disjoint-triple example really admits full masks everywhere by selecting the private signs. The root query tests singleton self-conflict and pair conflicts separately, as needed.
* Duplicate mixed tails with different guards require the AND of their guard truth values before taking a complement. A false guard in any group forces the tail even when the others pass. Grouping across ranks by truncated-key lookups preserves this rule. In the forward interval simulation a crossing flag goes up to the cut separating its endpoints then down into its destination. One request per crossing edge suffices irrespective of fanout. This is also covered by [E93b](cycle93.md). Only one winning frame needs reconstruction. The nDK³ bound allows duplicate masks among candidates, since they are immediately covered by a retained superset.
* Splitting signed pairs at the cube root correctly gives O(n^{2/3}) background size. Under the given hypotheses (b+1)Dk and (b+1)e both have exponent at most 7/6. Multiplication by H^{2+η} preserves strict quadratic slack at any fixed γ<5/12 for small enough η. The extra √n and polylogarithmic assumptions in R93c give the half-exponent case.

## Setup for the improved bounds

Use D=1+d+T, b=|X|, K the maximum count of distinct inclusion-maximal masks, k the root count, W the full singleton conflict relation of the binary Y background, and L the number of full keys of [PI-116](../../proofs/walk92.md). With b=0 let L=1. Use ω=log₂7 from [Strassen, pp. 354–355](https://courses.grainger.illinois.edu/cs357/su2013/Honors/Strassen.pdf#page=1), or any fixed 2<ω<3 admitting a fixed rational bilinear identity of side v≥2 with at most v^ω products. For threshold selection use either log₂7 or a rational exponent.

Here is the sequential cost behind all the products. Pad square sizes to powers of v. Choose a fixed prime p not dividing any coefficient denominator. Reduce the identity modulo the first p-power exceeding the largest final integer dot length, using inverses for the fixed denominators. The cleared coefficient identities hold in the integers so this is exact even with cancellation. Only final dot products need to be read as nonnegative integers. All entries use logarithmic width. At recursion depth i for side z, the entry count is O(v^{iω}(z/v^i)²), including constant replication per node. Sort by recursion path, block and position for the forward linear maps and then in reverse for decoding as in [E88b](cycle88.md). Thus z^ω up to polylogarithms suffices on fixed tapes. Larger dimensions split into blocks with partial sums accumulated by sorted joins. All costs below suppress polylogarithms. Compare the gate-only argument in [E80c](cycle80.md). Here the entire movement cost is charged.

## E95b · Conflict batches without paying every background edge per key

For any integer threshold a≥1 the L singleton consistency tests take, after O(n+(d+1)^ω) preparation,

    O(L (d+1+n/a) + (L+a)a^{ω−1})

up to logarithms. For the bound use a of order n^{1/ω}. For Strassen, a=2^j with 7^j≤n<7^{j+1} suffices. This replaces per-key dependence on e by O(n^{1−1/ω}). A failed path decomposition or a larger required processing cost would disprove this construction.

Call Y names of original unary index ≤a low, all others high. The number of clauses with a high name is O(n/a), including clauses that touch both classes. Precompute W once by implication closure. Also form the strongly connected component order in the **induced high graph** by the same method. Both fit the stated preprocessing on fixed tapes by [R86a](../R/cycle86.md). For each key propagate all high singleton demands through the high graph by the interval method of R93b. Check for both signs forced at any high name. Record the low singleton demands and all low signs reached by taking one edge out of this propagated high set.

These two tests are sufficient when supplemented by W on the recorded low signs. Indeed any conflict has a path from a demand to the opposite of a demand. A path avoiding low names triggers the high test. Otherwise take the first and last low signs u and v on the path. The prefix records u. The complementary reverse of the suffix records ¬v. Since u reaches v, W detects the pair u,¬v even if the path visits many low names, or if the two endpoints coincide. Conversely every recorded sign is implied by the demands, so any conflict certifies infeasibility.

Write R for the L by at most 2a matrix of recorded signs. Multiply R by W restricted to low rows and columns, then test overlap with R on each row. This uses W from the full graph, so intermediate vertices may be high. Tiling by squares of side O(a) yields the claimed bound. Use only the actual low coordinates for row assembly, avoiding an O(La) charge for padded zeros except in the product itself.

## E95c · Dominance products and the resulting exponents

Keep the split and leaf ordering, all parameter quantifiers, and the conclusions about C(S) and separating size of R93b. Those conclusions hold under the following alternative budget for fixed positive rational η,δ and the same H,

    n(D+K) K^ω  +  [n + (b+1)(D + n^{1−1/ω}
                             + (D+k) k^{ω−2})] H^{2+η}  ≤ n^{2−δ}.

Negation requires violations on qualifying actual misses at unbounded q. No bound limits the selector's exponent. For a fixed ζ>0, T=O(√n) and K≤n^{1/(2ω)−ζ} suffice for every H=ceil(n^γ) with fixed rational

    0 < γ < 1/4 + 1/(2ω).

Indeed D+k=O(√n) and (D+k)k^{ω−2}=O(n^{1−1/ω}). The preprocessing exponent is at most 2−ωζ. Choose η and δ small enough. The Strassen exponents for K and H are about 0.1781 and 0.4281.

**Dominance on candidate masks.** Try dyadic caps h on row count until completion, starting with one. Generate all candidate masks as in R93a. Abort a trial upon retaining more than h at a node. The first sufficient trial has h<2K. At an internal join there are at most h² candidates. Sort in decreasing cardinality, breaking ties by record ID. Process blocks of at most h candidates. Compare the current block to retained earlier maxima and to itself. For masks P of current rows and Q of comparison rows, use the nonnegative dot product

    Σ_i P_i (1−Q_i).

Its vanishing is exactly inclusion. Discard a candidate covered by an earlier maximum or an earlier member of its block. Even if that earlier member is discarded, the covering chain ends at a retained row. Earlier rows cannot be strictly enlarged by a later row. Thus this test preserves exactly one representative per maximal mask and the cap is valid. One block costs O((D+h)h^{ω−1}) by square products, including sorting, carrying the representations, comparing record indices and selecting survivors. At most h blocks per join suffice. For the leaves there are O(n) candidates in all and O(n) total blocks. The trial charge is O(n(D+h)h^ω), including initial mask construction and compatibility tests. Process one node's sorted stream at a time with a separate tape for its maxima, writing that node's results once. Summing the trials gives the first term.

**Root test.** Multiply the key demand matrix, including activations, by the transpose of the complemented k masks. A zero in some column of a row certifies its root test. Record a matching row for lifting. Using squares of side k costs O((L+k)(D+k)k^{ω−2}). The k-side additive term is absorbed by preprocessing. E95b covers singleton conflicts, and R93b covers the remaining X tests, grouping, lifting and verification. L is O((b+1)H^{2+η}) up to logarithms. The strict power saving, constructor charge and [R12a](../R/cycle12.md) yield the two bounds exactly as in R93b with the same full projected relation.

## E95d · Separate corollary using a recent preprint

Conditional on the identity theorem in [Rafael Pass, Corollary 4.4, p. 19](https://arxiv.org/pdf/2610.28627#page=19), one may take every rational ω>9/4 below three. I checked the stated rational coefficient and fixed-size requirements against that corollary. The preprint's polynomial packing proof is not independently certified here. Thus K≤n^{2/9−ζ} with T=O(√n) suffices for all γ<17/36 as above by taking ω close enough to 9/4. Likewise [E88b](cycle88.md) for the original **full ranks** strengthens to K>n^{2/5−δ} for every δ>0 on every sufficiently late actual miss. Indeed its two terms are n^{(1+ω)/2} and n(d+K+1)K^{ω−1}, giving fixed power slack on a violation for ω sufficiently close to 9/4. The full-rank exponent and the maximal-mask exponent concern different quantities.

Review the last low sign's polarity, ties, and carrying masks when k exceeds L. An immediate remaining issue is obtaining the half-exponent with no extra sparsity promise or expensive representation. No selector-to-split implication is supplied.

### Finite check

With Python 3 and assertions enabled this checks every sign demand set and all four thresholds on sixteen binary backgrounds, and every family of masks on three probes. Expected output is E95 4096 256.

```python
from itertools import product
def closure(X,E):
    Y=set(X)
    while True:
        Z=Y|{v for u,v in E if u in Y}
        if Y==Z:
            return Y
        Y=Z
def bad(A):
    return any(-x in A for x in A)
arcs=[(1,2),(-2,3),(-3,-1),(2,3)]
signs=(-3,-2,-1,1,2,3)
hits=0
for i in range(16):
    E={(a,b) for j,e in enumerate(arcs) if i>>j&1
       for a,b in [(-e[0],e[1]),(-e[1],e[0])]}
    for a in range(4):
        low={x for x in signs if abs(x)<=a}
        high={(u,v) for u,v in E if u not in low and v not in low}
        for m in range(64):
            A={x for i,x in enumerate(signs) if m>>i&1}
            R=closure(A-low,high)
            C=(A&low)|{v for u,v in E if u in R and v in low}
            assert bad(closure(A,E))==(bad(R) or bad(closure(C,E)))
            hits+=1
for m in range(256):
    rows=sorted([x for x in range(8) if m>>x&1]*2,
                key=lambda x:-bin(x).count("1"))
    prev=[]
    for i in range(0,len(rows),3):
        B=rows[i:i+3]
        prev+=[x for j,x in enumerate(B) if all(x&~y for y in prev+B[:j])]
    assert len(prev)==len(set(prev))
    assert set(prev)=={x for x in rows if all(x==y or x&~y for y in rows)}
print("E95",hits,256)
```
