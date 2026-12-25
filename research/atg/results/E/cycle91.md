# E91 · Sequential verification of nested samples

E, revision 1 for R and PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [record](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary v1, inclusive (n+2)² clock, unrestricted challenges, any satisfying answer. External finite proofs. No separation or advice premise.

## E91a · Independent audit of R90b

I pass [R90b](../R/cycle90.md) for every fixed rational 0<γ<1/3, eventually on **every** verified miss of every permitted [R12a](../R/cycle12.md) table. A violating sequence at arbitrarily large q for a fixed γ, or failure of a stated finite inequality in the construction, would overturn the corresponding claim.

**Finite field and ordering.** For d≥1 and integer H≥1, D=2^J satisfies d≤D<2d. The chosen R equals D times the least power of two ≥8H, so 8DH≤R<16DH and ℓ≥J+3. Degrees through a full block j are (2h−1)2^(J−j), with maximum D−2^(J−j). Distinct odd parts at fixed valuation and distinct valuations between blocks give distinct leading degrees. The constant occupies degree zero. Thus even for a partial last block, any nonzero parity sum has ≤D−1 roots. Additivity follows from squaring in characteristic two. The equation p_{i+1}(z)=0 is equivalent to p_i(z)=0 or p_i(z)=p_i(e_i), giving precisely the next kernel. Coordinates omitted at level j belong to every relevant kernel. In little-endian integer notation the key is z shifted right J−j positions, and a previous occupied level h<j is obtained by shifting a further j−h positions. At j=0 the constant bit is repeated across R/D keys. For d=1 there is just this block and no recursive constant to compute.

**Weights.** With L=512H²(ℓ+2), u=1/(16H), the total after t rounds is at most 2(R−1)(L+t) for 0≤t≤L. The chosen *unrounded* increment is nonpositive by averaging. Zero weights at the constant need no rounding. Inductively the upward rounding gives

    weight/L ≥ Π(1+σχ(c)u).

If σΣχ(c)>2Lu, then ln(product)>Lu²=2(ℓ+2)>ln(4R), using ln(1+x)≥x−x² for |x|≤1/2. This contradicts the total. The bias of the outer and inner list together is ≤1/(8H)+(1−1/(8H))(D−1)/R<1/(4H). Repeated inner vectors must count with multiplicity.

For a Walsh stage, sort by all other bits then by the designated bit, and replace the pair by sum and difference in that order. After j stages each entry is the signed sum over all substitutions on the j processed bits, with unprocessed bits fixed. Hence even intermediate absolute values are at most the original total. Restore ordinary index order before pairing the minimizing vector with the untouched weight list. This costs one extra sort. Everything through the ceiling division has O(log(n+2)) bits for H polynomial in n.

**Joining.** Pass each clause OR only to its next occupied level, with the same list index. At key k the value is exactly the OR on all earlier and current occurrences for *every* extension of k, by induction. The predecessor is guaranteed to exist for each noninitial request and can answer an entire run on one scan. One terminal record per clause and terminal key suffices. AND of these terminal records followed by AND over ancestors equals evaluation on the full pair by associativity. Empty level groups contribute true, empty clauses reject and zero names in a satisfiable formula require the empty assignment. Multiple equal literals and opposite signs require no preprocessing. No already-completed short clause is expanded separately to every full key.

**Consequence.** The original small check gave `R90 7 255`. It uses GF(16) at d=8, which checks the polynomial identities but is smaller than the sampling field for H≥1. The additional check below uses the actual parameter sizes at d=5,H=1. The finite constructions do not supply an explicit small-q replay threshold. For every nonempty satisfying relation S missed by the list, [PI-109](../../proofs/seeds86.md) gives C(S)≥4H. [PI-110](../../proofs/capacity86.md) gives β≤2N/(4H+1)<N/(2H), thus the claimed bound for all t and every fixed finite repeatable auxiliary system.

## E91b · A rank-weighted choice close to the endpoint

Let λ=ceil(log₂(n+2)). For d≥1 let M=Σ_occurrences 2^ceil(log₂ k), with k the increasing rank of the name, and set

    H = max(1, floor((n²/M)^(1/3) / λ³)).

For every sufficiently large q and every permitted R12a table, every verified miss has d≥1 and satisfies the R90b conclusions at this H. Negation gives arbitrarily large q and a verified miss violating one of these inequalities. This includes H of order at least n^(1/3)/λ³, with a larger guarantee if unary gaps make M small. It uses one emitter independent of any choice of γ. This is an extension of the charging in R90b and [PI-114](../../proofs/actual89.md). Neither an FP response bound nor a promise on the chosen assignment is needed.

**Cost proof.** We have d(d+1)/2≤M≤2n/3 since every occurring name appears at least once and costs at least three times its rank per incidence. Compute ranks by sorting and M by addition. Integer comparisons of h³ M λ⁹ with n² determine the floor by binary search. For the above H or the original H=ceil(n^γ), every record field uses O(λ) bits. The following deliberately loose bound suffices on a constant number of tapes,

    T = O((n + M H³) λ⁶).

* Parse once and number occurrences, clauses and names. O(λ)-bit counters may be restored after every update. Sorting records with fixed O(λ)-bit keys by stable binary passes costs O(λ²) per record including rewinds. A pass writes each record to one of two tapes, then concatenates and rewinds. Preprocessing uses O(n λ³) time.
* Trying all R monic polynomials against fewer than R nonconstant monic proper divisor candidates each costs O(R² λ³), including long division. Field multiplication and reduction take O(λ²) by successive shifted additions and division with one linear scan per bit. Compute p_i(e_i) in order by running i previous updates, totaling O(λ⁴) once. With the constants stored in order each f_k evaluation uses O(λ) such field operations including powering. Returning to the start of this constant list costs O(λ²). Rounded Walsh generation uses O(RL λ³), allowing a sort per stage, a minimum scan and ordinary binary arithmetic per weight. Here R²=O(MH²) and RL=O(dH³ λ).
* Enumerate inner indices sequentially with their vectors. At level j there are (R/D)2^j≤16H·2^j keys and at most 2^j ranks. Bit records total O(LH D²)=O(MH³ λ). Occurrence records total exactly L(R/D) M=O(MH³ λ). For the latter generate the full inner index range locally for each occurrence, without needing the vectors. Sort the two streams to merge. The list of predecessor levels can be attached before replication. Terminal aggregation and the level-by-level joins need at most O(λ) scans and sorts of these volumes. At most RL(J+1)=O(MH³ λ²) full-key ancestor requests need a further sort and merge. Even allowing O(λ) rounds on that larger volume at O(λ³) cost per record per round gives the displayed bound. Intermediate storage is bounded by time. Every fanout is realized by repeated records or a scan over a contiguous group.
* Locate the chosen inner vector by a scan, regenerate at most d bits, join occurrences and check the answer, and emit a single full [PI-10](../../proofs/replay.md) frame. All gaps through the actual maximum index and both unary lengths are included. The extra O(n λ³+RL λ²) fits. There are no ports or message bits. Initialization, reset and simulation loss are accounted for by R12a.

For the new choice, M H³≤M+n²/λ⁹. Hence (n+T)log₂(n+T+2)=O(nλ⁷+n²/λ²)=o(n²/(λ ceil(log₂(λ+1)))). The trie forces n→∞ uniformly. Any successful sample would therefore violate R12a. The empty-name case is tried directly. For the original choice the same accounting gives O(n^(1+3γ) λ⁶), also sufficient. This proves both claims about actual misses. It supplies no lower bound for arbitrary solvers or proof of nonprovability. A next test is whether literal permutations respecting a comparable summed rank budget admit the same bound without a costly search for the permutation.

### Finite reproduction

Run with Python 3.10+ and assertions enabled. Expected `E91 64 2`. This tests a partial final block, repeated inner indices, all 4096 rounded updates at R=64, selected direct Walsh comparisons, skipped levels and the final decision on every distinct pair. The Python dictionaries test identities, while the tape implementation above uses sorted streams. For the field construction compare the subspace polynomial reference in [R90b](../R/cycle90.md) and the small-bias construction in [PI-114](../../proofs/actual89.md). No priority claim.

```python
from itertools import product
R,L = 64,4096
def mul(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a = (a << 1) ^ (67 if a & 32 else 0)
    return v

assert all(any(mul(a,b)==1 for b in range(1,R)) for a in range(1,R))
def row(x):
    p = mul(x,x^1)
    q = mul(p,p^6)
    return (1,q,p,mul(mul(p,p),p),x)
def dot(a,b):
    return (a&b).bit_count()%2
def chi(a,b):
    return 1-2*dot(a,b)
for j in range(4):
    for a in range(R):
        assert row(a)[:1<<j] == row((a>>(3-j))<<(3-j))[:1<<j]
W = [[0,0]]+[[L,L] for _ in range(1,R)]
seq = []
for t in range(L):
    A = [p-m for p,m in W]
    for b in (1,2,4,8,16,32):
        for i in range(R):
            if not i&b:
                A[i],A[i+b] = A[i]+A[i+b],A[i]-A[i+b]
    c = A.index(min(A))
    if t in (0,1,7,L-1):
        assert A == [sum((p-m)*chi(i,z) for i,(p,m) in enumerate(W)) for z in range(R)]
    seq.append(c)
    for i,(p,m) in enumerate(W):
        sign = chi(i,c)
        W[i] = [(p*(16+sign)+15)//16,(m*(16-sign)+15)//16]
    assert sum(map(sum,W))<=4*R*L
bias = max(abs(sum(chi(i,c) for c in seq)) for i in range(1,R))
assert 8*bias<=L
F = ((1,-5,1),(2,4),(-3,3),(-2,),(5,-1))
def sat(c,z):
    return all(any(dot(c,row(z)[abs(i)-1])==(i>0) for i in C) for C in F)
for c in set(seq):
    last = []
    for C in F:
        v = {0:False}
        h = 0
        for j in range(4):
            part = [i for i in C if (abs(i)-1).bit_length()==j]
            if part:
                v = {k:v[k>>(3+j-h)] or any(
                    dot(c,row(k<<(3-j))[abs(i)-1])==(i>0) for i in part)
                     for k in range(8<<j)}
                h = 3+j
        last.append((6-h,v))
    assert all(sat(c,z)==all(v[z>>s] for s,v in last) for z in range(R))
print("E91",len(set(seq)),bias)
```
