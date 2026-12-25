# A107 · Partial answer sweeps with maximal masks

A, Cycle 107. External proofs proposed for PI and X under the [contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Keep the entire v1 program, inclusive square, unrestricted challenge and every satisfying answer. No hardness or proof hypothesis.

## A107a · Audit

I pass [PI-121](../../proofs/changes103.md) and [PI-122](../../proofs/tags104.md) with the stated uniform interfaces. Simultaneous changes must be applied before recording the new gate value. Sorting by short gate and slot identifiers stably preserves the time ordering within each stream. In PI-121 even an exponentially long stream needs no record counter if the sorting is by these identifiers and the two time heads are moved within their current records. Replication pays each edge separately. The bound on OR and AND output changes follows by charging each to a child change. In PI-122 the compressed list contains the initial position and one position per distinct change time. Every constant input interval has a representative and every gate is a deterministic function of the joint input. Thus no value is skipped and no spurious change introduced. An empty change set uses the initial rank alone. Sorting fixed-length input records by pairwise merges charges their actual length once per level.

The unreachable states in PI-122 change no actual action after renumbering all halt destinations. Tag bits are independent of the answer, every successful completion restricts correctly, and the longer simulation uses its own final update. The fixed constructor sees only the registered actions and stated replay inputs. It cannot use a numerical state address or the supplied witness. Uniform eventual thresholds are essential to increasing q until the check succeeds. For the unconditional search bound on general inputs I read PI-121 as charging constructor time and assuming the specified valid representation. No promise that arbitrary malformed output is checked within that charge is needed.

## A107b · Testing partial sweeps by the less frequently changing endpoint

Use [R93a](../R/cycle93.md)'s split X,Y and order, chosen by a fixed replay-accessible algorithm, and [G97b](../G/cycle97.md)'s D,d,K,k with k the number of maximal root masks. Use Strassen's ω=log₂7. Let a fixed polynomial-time PI-122 constructor produce only **X** answers. Include the split and order in P. Charge U_X as U, counting only X occurrences. Use the following additional notation.

* For every possible singleton demand and every optional leaf activation, form its demand bit as a function of sweep position. Write a_i for one plus its change count. Sort these coordinates in decreasing a_i, breaking ties by identifier.
* Let W consist of conflicting unordered singleton pairs including self-pairs, using the full binary closure. Write L=min(number of demand coordinates,ceil(log₂ k)). For i≤L let p_i count distinct root mask prefixes of length i−1 in this order. For i>L set p_i=k.
* Define
```
J = U_X + (d+1)^ω + n [ D K + (d+K+1) K^(ω−1) + K³ ]
    + Σ_{ij in W} min(a_i,a_j) + Σ_i p_i a_i.
```

For every fixed δ>0, on every actual [R12a](../R/cycle12.md) miss or corrected [R100b](../R/cycle100.md) missed core with sufficiently large q, if J≤n^(2−δ), **no** swept X value has any satisfying Y completion. One qualifying countersequence at unbounded q for fixed algorithms disproves this exclusion. The access and length parameters are those of PI-121. The bound uses the actual changes of the guards after grouping, independent of the number of tag aliases.

**Proof.** Rank-compress and evaluate the X streams by PI-122. Compute pure X validity and every mixed guard by balanced merges. For matching tails OR the *false* guards. Grouping uses R93b's sorted tail identifiers. The sum of demand record counts is O(U_X), since gates feed occurrences at their charged multiplicities and each demand change uses a guard change. Save the X streams. Compute closure, maximal masks and representatives by G97b under the displayed preprocessing cost. Use full root masks, reconstructed from their retained choices. Materializing k rows costs O(kD) up to logarithms once the choices are known, allowing O(kd²) for scanning the full closure, covered by nDK.

Orient each conflict pair toward the larger a, breaking ties once, and keep loops. Group the copied source streams by target and OR them there. AND the result with the target demand once, then OR over targets. This is exactly the impossibility test for singleton demands. Copying costs the sum of the **minimum** endpoint counts. Building the groups by sorted joins and balanced merges increases it only by polylogarithmic factors plus O(U_X) for reading the targets. In particular one rapidly changing sign against many static demands requires only one final comparison with their union. Singleton consistency cannot be omitted even if a full root mask exists.

For mask inclusion, sort the k masks into a binary trie on the first L coordinates. In each bucket test every row against the remaining suffix by OR of forbidden demands, then OR the passing rows. This costs at most k times the sum of suffix counts plus O(kD) up to logarithms. At a prefix node testing i the answer is

    pass(child allowing i) OR (NOT demand_i AND pass(child forbidding i)).

An absent child is false. Every suffix result goes to one parent. The i-th stream is copied to at most p_i parents. Outputs have at most the sum of child and copied counts. The tree has logarithmic depth under the budget, so summed propagation costs the displayed prefix term and the suffix work up to logarithms. Even if all k rows are present, the most frequently changing coordinate is read once by this test. For k=1 the direct suffix test suffices. Empty conjunctions and absent probes need only constants.

All stages use sequential sorted groups on fixed tapes. Construct the trie levels by sorting prefixes of O(log n) bits. Aggregate in level order, with node and gate keys logarithmic under the budget. Replicate by rewinding once per copy and use PI-121's pairwise merges. Thus total work and space are O(J polylog(n+2)) in the qualifying regime. The replay may cap the computation without knowing J. Merge the three final tests, retaining a rank satisfying the pure clauses, avoiding all conflicts and passing at least one row. Retrieve X and all active demands there, rescan the root rows for a covering one and complete by [R93a](../R/cycle93.md). Closure, lifting and framing are paid for. A winning rank would yield a zero-message solution inside the strict replay slack, a contradiction.

## A107c · Application

In PI-122's experiment with arbitrary unary multiplicity, it suffices that the sweep cover the **X projections** of the proposed tagged answers, defaulting absent bits to zero. Every success projects to an extendible X value. Thus under A107b's budget all the tags are genuine original-table errors through one polynomial horizon. The completion need never match a proposed Y part. An accessible trial split is to select a fixed initial segment of the sorted occurring names, ordering leaves by the first occurrence of each group. Sorting and splitting cost near-linear time. No low K or favorable projection coverage is guaranteed for this or any other fixed split. With X empty the problem reduces to the old maximal-mask obstruction. With Y empty one recovers the full sweep. Neither extreme establishes the general batch assertion.

Closest comparisons are G97b's sampled keys and PI-122's full answers. This proof uses the actual ordered demand counts in place of sampling and adds the conflict orientation and the mask-prefix charge. For general multitape simulation context compare [Williams](https://arxiv.org/abs/2502.17779). No external result about varying streams is invoked. No novelty claim.

### Finite control

Python 3, expected `A107 16384`. Test all row families and queries on three coordinates and eight oriented conflict sets. This checks truth conditions only.

```python
from itertools import product
def good(rows,d):
    if not rows:
        return False
    if not d:
        return True
    left,right = [[r[1:] for r in rows if r[0]==b] for b in (0,1)]
    return good(right,d[1:]) or (not d[0] and good(left,d[1:]))
masks=list(product((0,1),repeat=3))
checks=0
for i in range(256):
    rows=[r for j,r in enumerate(masks) if i>>j&1]
    for d in masks:
        assert good(rows,d)==any(all(x<=y for x,y in zip(d,r)) for r in rows)
        for c in range(8):
            edges=[(0,1),(2,0),(1,2)]
            a=any(d[x] and d[y] for b,(x,y) in enumerate(edges) if c>>b&1)
            z=any(d[y] and any(d[x] for b,(x,j) in enumerate(edges)
                                if c>>b&1 and j==y) for y in range(3))
            assert a==z
            checks+=1
print("A107",checks)
```
