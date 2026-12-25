# R93 · Exact projections by combining optional clauses with a nested sampler

Cycle 93, R. Proposed for PI and E review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [record](../../baseline/Track_A/CLAIM_TEMPLATE.md). Standard finite mathematics. All results use ordinary v1, inclusive (n+2)² updates, n raw formula bits, arbitrary satisfactory output with gaps restored, complete table available to the selector, no selected-length or polynomial-degree limitation. No separation or proof hypothesis.

## R93a · Minimum representative count

Partition the d occurring names of a satisfiable word into X and Y. Drop tautological clauses and duplicate literals, keeping the names. Classify clauses by number of Y literals.

* Pure X clauses are tested directly. Pure Y clauses of size one or two form a fixed binary background B.
* Each pure Y clause of size at least three is a mandatory leaf. In mixed clauses the X disjunction is the guard. If false, the Y disjunction (tail) is demanded. Group by identical tail, activating the group when **any** guard is false. Singletons demand one Y sign. Each distinct longer mixed tail is one optional leaf, including tails of size two. Write T for their number.

Order mandatory and optional leaves in a balanced tree as in [PI-112](../../proofs/residual87.md). Compute conflict # by B alone using the ordinary unit implication edges and binary implications. Two signs conflict iff one implies the opposite of the other. As in PI-112, a chosen set extends exactly if conflict-free, including self-pairs. The closure of the chosen set must avoid opposites and then extends by assigning complementary unassigned components in topological order.

Choose one sign per leaf, allowing an extra skip option on each optional leaf. Require internal legality under #. At node A the exterior probes are all Y signs at leaves outside A, all possible demanded singleton signs anywhere, and one activation bit per optional leaf anywhere. The mask P contains every probe sign compatible with the choices and every activation bit except those for skipped leaves. There is no consistency condition on probe subsets D. The test is [D⊆P].

**For every node**, the minimum number of actual rows preserving the existential test at all probe subsets is exactly K_A, the number of distinct inclusion-maximal realized masks. A smaller preserving set or a failed join as below refutes this. A maximal mask P requires an exact row at D=P. These rows suffice since every mask has a maximal superset. Their matching columns give an identity submatrix. Thus the minimum can be much smaller than the full rank. For k a power of two, take k disjoint positive triples (a_i,b_i,c_i) followed by k triples (¬a_i,d_i,e_i), X empty. At the left child there are 2^k distinct masks, giving rank 2^k by PI-112. The full mask is attainable at every node, so every K_A is one.

Test any pair of stored child rows for compatibility by checking right chosen signs against the left allowed mask. Intersect masks and restrict to parent probes. A legal pair omitted by child pruning can be replaced first on the left, preserving compatibility since the right choice was allowed. Then do so on the right by symmetry. Both replacements only enlarge the parent mask since all parent probes are present on both sides. Consequently all maximal parent masks are generated. Carry chosen signs to lift a root answer. An empty tree has one empty choice allowing every probe.

At the root demand the active bits and the demanded singleton signs. Also test singleton mutual legality separately. If both tests pass and all pure X clauses hold, a root row and the singleton signs lift to a model of B satisfying all obligations. Conversely any successful completion supplies choices for all mandatory and active leaves and can skip all other leaves. Thus this recognizes the **entire projected relation**, including all partial assignments with multiple valid completions.

## R93b · A geometric obstruction on the projected relation

Take any fixed uniform split and order computed in O(n^(2−ξ)) sequential multitape time for fixed ξ>0. Let b=|X|, sorted by original name, D=1+d+T, K=max K_A (default one), k the root count and e the number of distinct unit and binary background clauses. Let S⊆{0,1}^b consist of all X assignments extendible to some full answer, N=2^b. For all fixed rationals η,δ>0 and every uniformly polylog-time computable polynomially bounded positive integer H=H(n), eventually on **every** [R12a](cycle12.md) table, allowed menu, payload and actual verified miss satisfying

    n D K³ + (n + (b+1)(e+D k)) H^(2+η) ≤ n^(2−δ),

there holds

    C(S) ≥ 4H,     separating size ≤ (N/(2H))^t for every t≥1,

including the repeatable auxiliary convention of [PI-110](../../proofs/capacity86.md). Negation requires fixed parameters and a qualifying violation at unbounded state counts. The extreme b=0 cannot occur under the budget for sufficiently large q.

### Preprocessing and storage

Build B once. By [R86a](cycle86.md) one implication closure with component order costs O(n+(d+1)^ω) up to logarithms, ω=log₂7. Keep the distinct condensation edges for later propagation. To group clauses by their complete sorted tails, build collision-free equal-length block names bottom up by sorting integer pairs, padding each tail to its next power of two with a reserved symbol and retaining the original length. Identify all exterior probes at each level by local versus global counts. Use O(D) bits per row including choices and masks.

All leaf alternatives together number O(n). At each join there are ≤K² candidates. Sort by node and decreasing mask cardinality. Within each node scan the retained maxima once per candidate on a separate tape. Discard covered candidates, otherwise append. No later strict superset is possible. This adds a factor at most K. As in PI-112 use sorted replications of child records and whole-record comparisons. The total charge up to logarithms is O(nDK³) plus closure and split. A polynomial row cap n² suffices on the stated domain. Index widths are logarithmic. The same time bounds cover workspace.

### Batch verification

Use [PI-116](../../proofs/walk92.md) on the b bits. For b=0 use a single empty sample. Preparation costs O((b+1)² polylog n). Group by pure X test or tail. Compute guard OR values per sample by [R90b](cycle90.md)'s increasing-rank joins, passing an earlier value only to the next occupied level of the same clause. At the terminal level take AND over completed guards with common tail and level, or over pure X clauses at that level. Truncated key lookups across levels now give each full sample the exact active probe mask and the pure X pass bit. There are at most D times a constant many groups, including the pure X group. With logarithms suppressed the cost is

    O((n+(b+1)D) H^(2+η)).

Indeed occurrence charges sum to O(n) by unary encoding. Replicate each final group only once per full key per level, using true for absent groups. The number of full keys is O((b+1)H^(2+η)) up to logarithms.

For each key test singleton mutual consistency in O(e+d+1) up to logarithms. Propagate true from demanded signs through the topologically numbered component graph and reject if complementary components both become true. This is forward evaluation of OR gates. On fixed tapes split the vertex interval in halves, partition edges into left, right and crossing and assign incoming flags to their halves. Process the left recursively with a request for each crossing source, send the returned flags into the right sorted by target, then process the right. Pass external requests for either half to that half, keeping one output request per vertex to obtain all flags. A single-vertex interval ORs incoming flags and answers all its requests. All lists fit sequential stacks with delimiters. Push suspended data for the right half, and store already answered requests while recursing, allowing reversal on pop. Across any depth each edge survives as an internal edge or at most one endpoint request and one flag. Sorting and copying charge only logarithmic factors. Complement tests use sorted joins. This avoids a scan per path step.

The root test costs O(D k) per key. On one success, close the chosen signs together with the mandatory demands and lift as in R93a. Reconstruct the successful X bits, restore gaps, verify and frame once. No access to the supplied answer, uncharged order, or program ports is used. Since d=O(√n), all work saves a fixed power below quadratic. The [R12a](cycle12.md) trie forces n→∞. Thus no sample can succeed and [PI-109](../../proofs/seeds86.md) and PI-110 apply with bias 1/(4H).

### R93c · Fixed exponents

Always e=O(n^(2/3)). Among names indexed at most n^(1/3) there are O(n^(2/3)) different signed pairs. Every other background clause costs at least n^(1/3) bits. Consequently, if T=O(√n), K≤n^(1/6−ζ) for fixed ζ>0, the conclusions hold for H=ceil(n^γ) for any fixed rational 0<γ<5/12. Indeed nDK³=O(n^(2−3ζ)) and (b+1)(e+Dk)=O(n^(7/6)). Choose η sufficiently small. If additionally e=O(√n) and k is polylogarithmic, any γ<1/2 works. A violation would refute the stated budget application. In the pure guarded singleton case with no wide leaves K=k=1 automatically.

The split need not be guessed. For example take any fixed polynomial-time-in-log-n computable rank threshold and use the initial segment, or use a charged structural algorithm. If the projected relation is the full cube then C(S)=0 regardless of Y width, contradicting the bound whenever the budget applies. Independent units on Y can make the unprojected relation cost exponential despite full projection. No proof yet forces a useful split on a certified selector's output.

### Comparison and next check

[Gaspers et al., p. 3](https://cgi.cse.unsw.edu.au/~sergeg/papers/GaspersMOSZ14.pdf#page=3) define strong backdoors by tractability after every restriction. Here a static binary background and optional larger clauses support charged batch evaluation. Compare [Bodlaender et al., p. 88](https://pure.tue.nl/ws/files/57608658/journaldeterministic_complete.pdf#page=3) on representative partial solutions. Parent repository §§655, 692 and 694 discuss clause branching and projection under binary EF extraction. No such assumption is needed here. The claimed advances over PI-112 are existential row minimization and one amortized trial for all completions. No priority claim. Next test whether paid constructions can reduce the fixed edge count e before sampling while preserving all singleton consistency queries.

### Local check

Run with python3 and assertions enabled. This enumerates all 256 probes in each of 16 binary backgrounds. It checks optional skips, dominance and lifting on a small instance. It does not verify asymptotic costs.

```python
from itertools import product

def models(B):
    for s in product((-1, 1), repeat=3):
        A = {i*x for i, x in enumerate(s, 1)}
        if all(A.intersection(c) for c in B):
            yield A

Y = {-1,1,-2,2,-3,3}
U = Y | {4,5}
edges = [(1,2),(-2,3),(-3,-1),(2,3)]
tails = [(1,-2),(-1,-3)]
count = 0
for i in range(16):
    base = list(models([e for j,e in enumerate(edges) if i>>j&1]))
    assert base
    def legal(A):
        return any(A <= v for v in base)
    def prune(rows):
        masks = {}
        for X,skip in rows:
            if legal(X):
                P = frozenset(U - skip - {y for y in Y if not legal(X | {y})})
                masks[P] = (X,skip)
        return [(P,masks[P]) for P in masks if not any(P<Q for Q in masks)]
    rows = prune([({x},set()) for x in (1,2,-3)])
    for j,t in enumerate(tails,4):
        leaf = prune([({x},set()) for x in t]+[(set(),{j})])
        rows = prune([(X|Z,S|T) for P,(X,S) in rows for Q,(Z,T) in leaf if Z <= P])
    for a in range(256):
        D = {x for j,x in enumerate(sorted(U)) if a>>j&1}
        should = any(D&Y<=v and v&{1,2,-3} and all(j not in D or v.intersection(t)
                       for j,t in enumerate(tails,4)) for v in base)
        assert should == (legal(D&Y) and any(D<=P for P,row in rows))
        count += 1
print("R93",count)
```

Expected output `R93 4096`.
