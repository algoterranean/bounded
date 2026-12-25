# R91 · First use, shared gates and the capacity of the local example

R, Cycle 91. Proposed audit and extensions for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [record](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-115](../../proofs/local90.md). External finite mathematics. No separation or proof hypothesis. Ordinary v1 raw length m=q+1+36q(⌈log₂(q+2)⌉+12), inclusive (n+2)², full table available to the responder, no selected-length cap and any satisfying answer.

## R91a · Independent audit

I pass PI-115 for every fixed uniform family, every fixed rational 0<γ<1/3 and all sufficiently large q on every permitted [R12a](cycle12.md) table and actual verified miss with nonempty successful preimage. A falsifier would give unbounded q and a violating cost or code on that domain.

Write d for the number of occurring names and w_i for the number of literal occurrences of the ith name in increasing order. A seed coordinate first used at output i belongs to the union of the first i local input lists. Thus at most iL ranks are needed there, including all ties. Counting occurrences instead of distinct inputs only enlarges this bound. The original unary name has index at least i, so 3Σ i w_i≤n even with gaps. Since w_i≥1 this also pays for one evaluation per output at each required key. For a shared graph with polylogarithmic ancestor lists per output, one may obtain those lists by simultaneous backwards traversal, sorting by gate ID, copying the two predecessors and deduplicating (output,gate) pairs per layer. This costs O(d polylog n) after extracting the reachable descriptions. If supplied many unrelated gates, prune first or batch the requests against the description within its O(n^(2−η)) construction size times polylogarithmic overhead. Polylogarithmic depth holds on every relevant path.

Repeated uses of the same seed bit need the same indexed inner vector and compatible outer key. The coarser polynomial evaluations in [R90b](cycle90.md) agree exactly with truncation. Thus even two copies evaluated separately give the same value. Restoring independent fair bits on unused coordinates is valid for both [PI-109](../../proofs/seeds86.md) and [PI-110](../../proofs/capacity86.md) because success ignores them. With no used coordinates, a nonempty preimage would yield the single successful output in the charged time. No orientation of a successful answer, including the supplied one, is assumed.

## R91b · A quantitative tradeoff for overlapping input sets

More generally let the same uniform construction produce an explicit layered bounded-fan-in circuit of depth polylog n with arbitrary sharing. Retain only gates feeding outputs, including input and constant nodes. Give its b used seed coordinates **any** uniformly computable ordering charged to the construction. For each gate g let u_g be the greatest rank in its input ancestry, default 1. Let o_i be the gate for output i. Define

    W = Σ_g u_g + Σ_i w_i u_{o_i}.

For any fixed rational γ>0 put H=⌈n^γ⌉. For each fixed δ>0, eventually every actual miss in this domain with nonempty preimage and WH³≤n^(2−δ) satisfies the two bounds of PI-115 with this H. Negation needs infinitely late qualifying misses violating either bound.

The ranks propagate by max through the layers. Evaluate each gate once per inner index and key at level ⌈log₂ u_g⌉. At an input evaluate its subspace polynomial, at an internal gate join to each predecessor using the coarser key obtained by truncation. Sorting requests by predecessor, inner index and truncated key permits one preceding record to supply arbitrarily many users. This also handles edges skipping layers. Replicate output values separately to their literal occurrences, then use R90b's per-clause joins. All records have logarithmic width. Repeated sequential scans, replication, rewinding and sorted joins over the layers cost O(WH³ polylog n) time and no more space. Field preparation contributes O(b²H² polylog n), absorbed because distinct input ranks alone sum to b(b+1)/2. Include construction, pruning and order computation in O(n^(2−η) polylog n). On any success restore gaps, verify and frame once. The zero-message R12a bound now applies with fixed power slack, including resets and interpreter cost. The failed distribution proves both inequalities as in PI-115.

For example suppose the ith output has at most L distinct input coordinates in its ancestry and there are G relevant gates. First use gives

    W ≤ G max(1,b) + Ln/3,      b ≤ dL,      L≥1.

With L=O(n^α), G=O(dL) this suffices for 3γ+2α<1. With G=O(d polylog n) it suffices for 3γ+α<1, even for large shared input sets. More sharply, a single parity of d inputs feeding all d outputs via separate final flips has G=O(d) and every output has d ancestors among the inputs. If w_i=O(1), W=O(d²)=O(n), retaining every γ<1/3. This is an accounting example, with no assertion it occurs on an actual miss. Arbitrary unbounded-depth circuits may cost additional passes. No converse from W to native time follows.

## R91c · Exact separating sizes in the nonlinear example

For every k,t≥1, in PI-115's final example the maximum separating code size and repeatable input alphabet are exactly 2^t before the gates and (2k+2)^t after them. A larger object or a failed construction refutes the respective bound. These are abstract success sets with no actual-miss assumption.

Write p(z) for parity and f(x,y,z)=p(z)+x·y over the binary field. Success is f=1. I pass the stated costs 1 and 2^k. On uniform failures the conditional z-character vanishes except for zero and all-ones masks. In the latter case summing the inner-product sign against any character of x fixes one y with weight 2^(−k), leaving a sign. The function 1−(−1)^f has exactly 2^(2k) nonconstant coefficients of that magnitude. In the flat case only the parity character occurs. This verifies both bounds using PI-109.

For capacity, over the binary field index a matrix by words u,v and put M_uv=1+f(u+v). Its diagonal is one. Expanding gives the two rank-one terms 1+f(u) and f(v), and 2k cross terms. Thus rank ≤2k+2. On any separating code the t-fold matrix restricts to the identity, giving the upper bound. Compare [Brouwer and Haemers, Theorem 3.7.8](https://aeb.win.tue.nl/2WF02/spectra.pdf#page=55). The repeatable bound follows by concatenating r uses and partitioning by the final auxiliary state as in PI-110, then taking rth roots. In the flat case the t parity values must distinguish all messages and every tuple occurs.

For attainment after the gates let s_i=e₁+⋯+e_i, s₀=0. Take the following 2k+1 pairs (x,y),

    (e_i,s_{i−1}), (e_i,s_i) for 1≤i≤k, and (0,s_k).

Any two distinct pairs have x·y′+x′·y=1. Within one index the two prefixes differ there. For different indices only the earlier index is present in the later prefix. The last pair meets every earlier unit vector. Complete each pair by z with p(z)=1+x·y, and include the all-zero word. Each nonzero word succeeds and every pairwise difference succeeds by the displayed cross term. Cartesian powers attain the bound even without auxiliary resources. This also shows that the general bias upper bound on code size need not be close to tight in this example. Unlike [PI-113](../../proofs/recoding88.md), the coordinate change here uses disjoint three-bit gates.

Review overlapping cones, truncation across skipped levels and the field of the fitting matrix. Next test the weighted bound for unrestricted depth with a charged sequential evaluation order. No unrestricted refuter or nonproof conclusion follows. The following Python 3.10+ control checks the explicit single-copy codes through k=32. It prints R91 32 66.

```python
def dot(x,y):
    return (x&y).bit_count()%2
for k in range(1,33):
    vectors=[(1<<i,(1<<(i+j))-1) for i in range(k) for j in (0,1)]
    vectors.append((0,(1<<k)-1))
    code=[(0,0,0)]+[(x,y,1^dot(x,y)) for x,y in vectors]
    assert len(code)==2*k+2
    for i,(x,y,z) in enumerate(code):
        for a,b,c in code[:i]:
            assert (z^c^dot(x^a,y^b))==1
print("R91",32,len(code))
```
