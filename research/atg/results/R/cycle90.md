# R90 · Sharing the verification of all sampled assignments

Cycle 90, R. Proposed proofs for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [record](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1 §01](../../Geometry_and_Independence.tex). External finite mathematics, with no separation, proof, randomness or advice hypothesis. Raw code length m=q+1+36q(⌈log₂(q+2)⌉+12). Use the inclusive (n+2)² clock, any verifying answer and the entire unrestricted challenge selected on the actual table.

## R90a · Audit of PI-114

I pass [PI-114](../../proofs/actual89.md), including its finite recoding version with a uniform sequential O(n polylog n) evaluation budget per sample. For every fixed rational 0<γ<1/6 all its conclusions hold on every verified miss of [R12a](cycle12.md) for all sufficiently large q. Its negation requires infinitely many state counts with a permissible table, verified miss and violating inequality for a fixed choice of parameters.

Indeed, the signed weight sum has zero expected increment under a uniform choice. For u=1/(16H), a signed character sum greater than 2Lu forces a log increase greater than Lu²=2(ℓ+2), exceeding ln(2R). Exact common denominators therefore suffice. A full scan per candidate c, comparing the resulting scalar sums and retaining the minimizing index, costs O(R²L² polylog n) across rounds. The length of each weight is O(L log n). A sequential reread of the inner list per outer element adds only O(RL polylog n). The two leading bounds before substituting d=O(√n) are O((d²H⁶+ndH³) polylog n). Thus even for the general recodings one can use H=⌊(n/d)^(1/3−δ)⌋ for any fixed rational 0<δ<1/3 and d≥1. Both terms save a fixed power because n/d=Ω(√n). The empty assignment is tried separately at d=0. I pass the applications of [PI-109](../../proofs/seeds86.md) and [PI-110](../../proofs/capacity86.md) with the claimed constants, including a fixed finite reusable auxiliary system.

## R90b · A stronger bound in the original coordinates

For every fixed rational 0<γ<1/3, for all sufficiently large q, every permitted R12a table and every verified miss (F,a), take d distinct occurring names in increasing order, N=2^d, S the entire satisfying relation on those names and H=⌈n^γ⌉. Then

    C(S) ≥ 4H,         size ≤ (N/(2H))^t

for every length t≥1 separating code and every repeatable input alphabet of PI-110. Negation requires unbounded q with some admissible table and actual miss violating either bound. No assumption about the responder's running time or the length of the selected word enters. Arbitrary F-dependent near-linear recodings are reserved to R90a because the new test uses the order of the unary names.

### A sample with nested prefixes

For d≥1 put D=2^J the least power of two ≥d. Take a binary field of size R=2^ℓ the least power of two ≥8DH. Use PI-114's deterministic polynomial search by trial division, charged O(R² polylog n). Fix the ordinary binary polynomial basis e₀,…,e_{ℓ−1}. Define

    p₀(X)=X,     p_{i+1}(X)=p_i(X)²+p_i(e_i)p_i(X).

By induction p_i is additive, monic of degree 2^i, with kernel the span of e₀,…,e_{i−1}. Indeed the next kernel is the union of this kernel and its translate by e_i. The constants and evaluations through J take polylogarithmic time each. Compare subspace polynomials in [Frobenius Additive Fast Fourier Transform, §2.3](https://homepage.iis.sinica.edu.tw/papers/byyang/21820-F.pdf#page=3).

Put f₁=1. For block j=1,…,J and rank k=2^(j−1)+h, 1≤h≤2^(j−1), put

    f_k(X) = p_{J−j}(X)^(2h−1).

Keep k≤d. Degrees of nonconstant entries are distinct because they have distinct pairs of odd part and two-adic valuation, and are at most D−1. Thus every nonempty binary sum of the f_k is a nonzero polynomial of degree below D. For each outer field value z and inner list entry c use assignment bits ⟨c,f_k(z)⟩ over the binary field. The root bound and inner bias ≤1/(8H) give absolute bias ≤1/(4H) for every nonempty parity, as in [Alon et al., §5, Construction 3](https://johanhastad.se/almostindep.pdf).

For each j=0,…,J the entire first min(2^j,d) bits depend only on c and the field coordinates of z **after deleting the first J−j coordinates**. Indeed changing a deleted coordinate preserves every earlier polynomial. Call the retained string the level j key. Level J is the whole z. Every finer key gives all its coarser keys by truncation. At fixed c there are R/2^(J−j)=O(2^j H) keys at level j. This nested property permits reuse without assuming a free list of shared values.

### Faster deterministic inner construction

Use L=512H²(ℓ+2), u=1/(16H) and initialize PI-114's signed weights to the integer L. Each round select c minimizing the unrounded total after multiplication by 1+σχ(c)u, then round each updated weight **up** to an integer. The total grows by at most 2(R−1) per round and stays ≤4RL. Rounding up preserves the lower bound on each product. A signed sum above 2Lu forces its final weight above L exp(Lu²)>4RL, impossible. All weights have logarithmic bit length.

For the choice of c form the vector of positive minus negative weights at each character, zero at the constant. The increments divided by u are its Walsh transform. Compute them in ℓ stages, pairing indices differing in the next bit and replacing each pair by its sum and difference. Inductively this inserts the sign from that bit in the character pairing. A sort by the other bits and one scan suffice per stage. Intermediate absolute values are bounded by the total weights. Retain a minimizer by one scan, update and rewind. Total fixed multitape time O(RL polylog n). The generating cost is thus O((d²H²+dH³) polylog n) including the field.

### Batch verification by literal rank

Parse once and retain the clause and sign of each occurrence and the rank k of its name among the d names. Use j=⌈log₂ k⌉. Even if a clause has both a very high name and many small names,

    Σ_occurrences 2^j ≤ 2 Σ_occurrences k ≤ 2n/3.

For each inner list index and each level j key, generate the bits in block j by evaluating at the field element with deleted coordinates set to zero. Use repeated squaring and the above recursion. The number of bit records is O(LH Σ_j 4^j)=O(LHd²). Make an occurrence record per inner index and level j key for each occurrence **only at its own level**. There are O(LHn) records. Sorting on the index, level, key and name rank supplies the corresponding bits in a merge. Apply signs and take OR within each clause at this level.

Combine the nonempty blocks of each clause in increasing order of j. Each current key looks up the accumulated OR at the preceding occupied level of that clause by truncating its key and retaining the inner index. Sort these requests and merge with the preceding values, holding one returned value for a run of equal requests. This costs one request per current record, even across arbitrarily many skipped levels. The list of occupied levels and predecessors comes from sorting the original occurrences. One pass per level over all stored records loses at most a logarithmic factor. At the last occupied level of each clause its OR is complete. Take AND across all clauses ending at each level and key. Finally for each full pair (inner index,z) check these AND values at all its ancestors including its own level, again by sorted requests, using true for absent groups. This last pass has O(RL(J+1)) requests. Empty clauses reject. The conjunction with no names is handled directly.

All record fields have logarithmic length. Binary counters generate the requested copies and key ranges sequentially. Radix partition and concatenation on a constant number of work tapes charge every sort and rewind within polylogarithmic overhead. A single successful pair suffices. Regenerate that assignment, restore gaps through the exact original maximum, verify and emit the complete [PI-10 frame](../../proofs/replay.md). The responder's answer a is never read. Setup, intermediate storage and execution are bounded by

    T=O((nH³+d²H²) polylog(n+2))=O(n^(1+3γ) polylog(n+2)).

Here 3d(d+1)/2≤n. The fixed deterministic emitter uses zero message bits and no ports. R12a already charges trial initialization, simulation loss, resets, verification and native output. The trie makes n→∞, so (n+T) log₂(n+T+2)=o(n²/(log n log log n)). Consequently **every** sampled pair fails on every such actual miss. Apply PI-109 with ε=1/(4H) to get the cost bound and PI-110 with nonempty S to get the code bound. No aggregation of separate native clocks occurs.

### Scope and checks

The earlier [G32](../G/cycle32.md) and PI-114 root tests provide the contrast. The new steps are the degree ordering with nested keys, rounded inner weights and amortized verification by occurrence rank. A scan of the entire formula on each pair would lose the improvement. [PI-113](../../proofs/recoding88.md) concerns other coordinate choices. No general lower bound on witness production or nonproof follows. Next test a smaller biased list retaining the same prefix bounds at all levels.

Review unoccupied levels, joins with repeated requests, rounding direction and arbitrary long selected words. Run the following with Python 3 and assertions enabled. It prints R90 7 255, checking the nested prefixes and maximum outer root count in a small field. It omits inner-list generation and native simulation.

```python
# GF(16), d=8. Check all outer characters and nested prefix reuse.
def mul(x,y):
    z=0
    for _ in range(4):
        if y&1:z^=x
        y>>=1
        x=(x<<1)^(19 if x&8 else 0)
    return z
def val(a,j):
    if not j:return 1
    x=a
    for b in range(3-j):
        y=1<<b
        for h in range(b):
            y=mul(y,y^s[h])
        x=mul(x,x^y)
    return x
s=[]
for b in range(3):
    t=1<<b
    for z in s:t=mul(t,t^z)
    s.append(t)
def row(a):
    v=[1]
    for j in (1,2,3):
        u=val(a,j)
        z=u
        for _ in range(1<<(j-1)):
            v.append(z)
            z=mul(z,mul(u,u))
    return v
for a in range(16):
    for j in range(4):
        b=(a>>(3-j))<<(3-j)
        assert row(a)[:1<<j]==row(b)[:1<<j]
def zero(a,m):
    r=0
    for j,z in enumerate(row(a)):
        if m>>j&1:r^=z
    return r==0
roots=max(sum(zero(a,m) for a in range(16)) for m in range(1,256))
assert roots<=7
print("R90",roots,255)
```
