# E93 · Unbounded depth and an order found on tape

E, Cycle 93, revision 1 for PI and R review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim record](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary v1, inclusive (n+2)², actual verified misses, arbitrary answer, full table accessible to the responder. External finite mathematics. No proof, separation or density assumption.

## E93a · Independent audit

I pass [R91a–c](../R/cycle91.md) and [PI-116](../../proofs/walk92.md) in their specified domains. A single failed code, a parity outside the bound or a sequence violating the claimed running times would refute the corresponding audit.

* For first use, the union through position i has at most iL distinct seed indices, so every occurrence pays at most its original unary index times L. In a layered circuit the ancestry maximum never decreases along an edge. A consumer can truncate a finer key to the exact key of each predecessor. A repeated predecessor pays at most the consumer rank per incoming slot. Bounded fan-in is enough. Arbitrary fanout costs no separate factor. The sums over input gates pay for field setup. Independent unused coordinates preserve the bias bound. For R91c, the rank over the binary field is at most two plus the number of x and y coordinates by expanding the mixed term. The displayed pairs have cross term one even within each repeated index and against the last pair. The diagonal and all-zero completion therefore work in every tensor power. Iteration followed by conditioning on the final auxiliary state gives the claimed repeatable bound.
* In PI-116 the operator product is in chronological order on functions of the future state. Between two projections fix each inner increment first. Only the block coordinates used in this segment matter, and each is used at most once starting from independent uniform blocks. Thus the compressed operator is independent of the increments, so any intermediate signed increment annihilates it. In a run of r projections there are r−1 outer steps. Replacing a of the r−1 averages by errors destroys at most 2a adjacencies and pays λ^{2a}, leaving at least the exponent r−2. Outside the run the s−r errors finish the exponent s−2. Runs of length zero and one pay even more. Recycling slots across blocks is justified by the operator norm. The dyadic inner-list index makes XOR shifts well-defined even on repeated samples. The deleted coordinates of the initial field element never affect the retained bits at any later step. All small translation tables, the inner list and field description fit a polylogarithmic tape scan. Fixed s and polynomial H make the initial state and enumerated choices logarithmic in n in bit length. This supplies the projections, preparation cost and per-request time as claimed.

## E93b · Weighted propagation without a depth bound

Let a fixed uniform constructor reading F print in O(n^{2−τ}) multitape time for fixed τ>0 an explicit **topologically ordered** bounded-fan-in Boolean DAG computing an assignment to the d occurring names from seed bits. No depth or fanout bound. Include all input and constant gates. Gate addresses and seed names have logarithmic length. Use one gate per distinct used seed, merging duplicates by sorting and placing input gates first. Omit gates outside all output cones by reverse propagation of a reachable bit. For a gate g write A_g for its set of ancestral seed coordinates, including its own for an input. In a permutation of the b used coordinates put

    r_g = max({1} ∪ ranks(A_g)),
    c_g = 1 + Σ_{i with output gate g} w_i,     W = Σ_g c_g r_g,

where w_i counts literal occurrences. For any permitted order supplied within the construction budget, take fixed rational γ>0 and H=ceil(n^γ). For every fixed δ>0, eventually at all state counts q, every [R12a](../R/cycle12.md) table and allowed menu and payload, every actual verified miss whose successful seed set S is nonempty and W H²≤n^{2−δ} satisfies

    C(S) ≥ 4H,       separating size ≤ (N/(2H))^t

for N the full seed-space size, t≥1, including repeatable assistance as in [PI-110](../../proofs/capacity86.md). Negation requires unbounded q with these charges and a violating cost or code. Acyclicity alone without charged topological order is outside the assertion. E93c removes the supplied seed order.

**Propagation primitive.** In a topological list of G gates, suppose a gate emits a record list of length L_g≥1 to each successor, using a tag per edge and slot. Records have O(log n) bits, total sizes are polynomial, and the local processing cost is charged separately. One can deliver all lists in time up to polylogarithms

    G + Σ_{edges g→h} L_g.

Construct successor lists by sorting endpoints. Recursively split the gate interval into consecutive halves. An interval receives the lists on all edges entering it from earlier gates and returns lists for edges leaving it. Partition the incoming records by destination half, evaluate the left half, split its returned records by whether they feed the right half or leave the parent, and evaluate the right half with its combined input. Concatenate the outgoing streams. At a leaf group by input slot and execute the local procedure. Each edge record goes up one chain and down another, length O(log(G+1)). Pending right inputs and outgoing streams live on stacks, not separate tapes per level. Push a delimited stream onto a tape and pop it backwards, reversing again on a scratch tape if needed. Local generation, scans, rewinds and resets are charged to the active data only. Gate and edge descriptions can likewise be partitioned down the recursion. Reverse order with swapped edges permits the initial reachability pass with one-bit payloads, even at high fanout.

This is the circuit simulation technique of Pippenger as presented by [Williams, Theorem 4.2 and following paragraph](https://arxiv.org/pdf/2502.17779#page=17). The use here charges each variable-length table separately. Compare [R91b](../R/cycle91.md) and [E67](cycle67.md). No claim of novelty for ordinary circuit evaluation.

**Application.** Propagate maxima, then use PI-116 with rational η>0 such that γη<δ/2. Each gate receives the coarser tables of its parents. For each level ceil(log₂ r_g) key, look up the two or boundedly many parent bits by truncation, sorting requests and merging repeated keys. Evaluate its truth table and emit one copy per edge. Input bits are computed by PI-116. Each local table takes O(r_g H^{2+η} polylog n) work before copying. Copying outgoing records is charged to their destinations since r_g≤r_h on g→h. Replicate output tables per occurrence and combine the literal blocks by [R90b](../R/cycle90.md), using the level of the output gate for each occurrence. The terminal scan through all final keys is covered by W≥b(b+1)/2 when b>0. This also covers field preparation. With b=0 evaluate directly. Regenerate a winner once by the same interval algorithm, restore gaps, check and frame. Thus one fixed emitter without ports, advice or message takes at most

    O((n + n^{2−τ} + W H^{2+η}) polylog n)

time and no more space. This saves a fixed power. R12a forbids a successful sample as the trie forces n→∞. Adding independent fair bits on unused coordinates only to the mathematical distribution yields both inequalities by [PI-109](../../proofs/seeds86.md) and PI-110. The proof works also with H³ instead of H^{2+η} using R90b directly.

## E93c · Optimization over all seed orders

Replace W by its minimum W* over **every** permutation of used seeds in E93b. No order is provided. A falsifier has arbitrarily large q satisfying this weaker cost premise and a violating inequality. We prove a constant approximation on fixed multitapes, sufficient with polynomial slack.

**Supports.** Use the propagation primitive with sorted lists of A_g, merging predecessor lists at each gate. Since every input set passed to g is contained in A_g, bounded fan-in gives total time O((G+Σ_g |A_g|) polylog n), absorbed by W* up to logarithms. Compute occurrence weights by sorted joins. Ignore empty supports for the optimization since their charge is fixed. Let U be the remaining total weight. If b=0 stop. Every seed has a singleton input gate.

**Covers.** For dyadic prices λ from the first power of two ≥U, halving through the first price ≤1/(8b), form a bipartite graph of seed coordinates and gates, edges given by support membership. Charge λ per seed and c_g per gate. A vertex cover buys seeds and pays for gates whose supports are not fully bought. Let f(λ) be its minimum cost.

Find a cover of cost ≤4f(λ). Multiply all prices by the common power-of-two denominator and then by 2m where m is the edge count, obtaining integer capacities at least 2m. Initialize unit load per edge. Include in the cover each vertex at least half full and freeze all its incident edges. Double all unfrozen edge loads simultaneously, repeating this rule until all edges freeze. No capacity is exceeded because each active endpoint started below half full. The number of rounds is logarithmic in the greatest capacity. Cover cost is at most twice the sum of incident loads at selected vertices, hence at most four times total edge load, a lower bound on every cover cost in scaled units. Sorting by endpoint, summing and joining back by edge index each round costs O((m+G) polylog n) overall even across prices.

**Charging.** In descending price order append all newly bought seeds, ties arbitrary. All are bought eventually since the last cover costs at most 4λb≤1/2 and cannot leave any input gate uncovered. A block adds ≤4f(λ)/λ seeds. Before it begins the weight of gates still missing an input is ≤4f(2λ)≤8f(λ), including the initial block where f(λ)=U. Charge each new position the remaining weight just before that position. The sum equals the nonconstant part of W, so it is at most 32 Σ_λ f(λ)²/λ.

Fix an optimal seed order and write T(k) for the weight remaining after its first min(k,b) positions. For each price take the largest dyadic integer k≥1 with λk≤T(k), if any. Then T(2k)<2λk. Buying the first min(2k,b) seeds yields f(λ)≤4λk. At a fixed k the sum over these prices of f(λ)²/λ is at most 32 k T(k) by the dyadic series. Now Σ_k k T(k)≤2W* over dyadic k, since a gate completed at position r contributes through k<r only. For prices without such k, buying the first seed gives f(λ)≤2λ. Their sum of f(λ)²/λ is ≤16U. Thus W=O(W*) including empty supports. The order can be assembled by sorting first purchase times. Both extra passes and evaluation therefore fit the claimed budget.

Compare the single-machine weighted precedence scheduling problem in [ICALP 2023, Theorem 1.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.86/LIPIcs.ICALP.2023.86.pdf#page=4). Here the productive jobs are unit seed reads. Each gate weight accrues until all its inputs are available. The argument above uses only sequential scans and sorting. It needs neither transitive closure on all gate pairs nor a random-access scheduling routine. The next question is to charge only dependence on essential seeds rather than every syntactic ancestor, with a uniform way to discover the needed dependence. A geometric lower bound on every DAG implementation or exclusion of a verified refuter remains open.

Review the fanout charge, first and last price, and the order of truncation. The following Python 3 control exhausts every family of three nonempty supports on three seeds with singleton input gates added. It prints E93 343. This tests the cover algorithm only.

```python
from itertools import permutations, product
from fractions import Fraction
def trial(family):
    masks=(1,2,4)+family
    weights=(1,1,1,1,2,3)
    edges=[(i,j+3) for j,M in enumerate(masks) for i in range(3) if M>>i&1]
    order=[]
    for p in range(4,-6,-1):
        v=Fraction(2)**p
        caps=[v]*3+list(weights)
        load=[min(caps)/(2*len(edges))]*len(edges)
        while True:
            used=[sum(a for e,a in zip(edges,load) if j in e) for j in range(9)]
            assert all(x<=y for x,y in zip(used,caps))
            cover={j for j in range(9) if 2*used[j]>=caps[j]}
            if all(cover.intersection(e) for e in edges):
                break
            load=[a if cover.intersection(e) else 2*a for e,a in zip(edges,load)]
        assert sum(caps[j] for j in cover)<=4*sum(load)
        order.extend(i for i in range(3) if i in cover and i not in order)
    def work(o):
        return sum(w*max(j+1 for j,i in enumerate(o) if M>>i&1)
                   for M,w in zip(masks,weights))
    assert len(order)==3 and work(order)<=2560*min(map(work,permutations(range(3))))
for family in product(range(1,8),repeat=3):
    trial(family)
print("E93",343)
```
