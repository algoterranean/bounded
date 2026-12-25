# E9 · Independent audit of G8

**Decision.** I sign off on [G8a–d, revision 1](../G/cycle8.md) within the stated four-site, catalyst-free models. I reran the supplied enumeration and got (8,4,64) and (64,16,4096). No inference to normalized channel fidelity or v1 time is made.

* Projection first combines the x contributions. For each summand, Cauchy–Schwarz on b bounds its inner sum by √(row sum of |U| times column sum of |V|). Cauchy–Schwarz against √|H| over (a,c) gives the quoted mass bound. The final sum has m² terms. Thus L ≥ (Σ_abc √|Z(ab,bc,ac)|)²/m² and the limiting denominator is n³. Both before and after projection, limiting mass is n³. Cancellation within H can only weaken this lower bound on the original mass. This step uses ordinary convergence.
* The two determinant witnesses use row and column indices (a,bc) versus (b,ac), and (c,ab) versus (b,ac), respectively, switching the split from U to V. Each target is a permutation. Each summand is a matrix tensored with an outer product, after reordering. Likewise each fixed t=(a,c) has an identity minor of size n indexed by b. Their simultaneous nonvanishing defines one open neighborhood even when the support sets vary. Counting the supports gives n^(5/2)≤m²√(pq). These tests apply in Zariski closure.
* Every row of the construction uses only its own site labels. The surviving x=a+c fits since 2n−1≤nd. Negative local powers are permitted and the joint exponents are nonnegative. More generally, take d=⌈√n⌉, m=nd and kill b≥n at site 1. This covers **all binary powers** at the optimum integral s=⌈3r/2⌉ by padding unused input letters to 2^s.

## E9a · Exact integer threshold for large alphabets

For all integers n≥144 and m≥1, nonnegative degeneration exists exactly when m²≥n³. This extends G8a to nonsquare n in that range. A falsifier would violate necessity or defeat sufficiency at m=⌈n√n⌉. Necessity is G8a. The following direct sufficiency proof also works with column-monomial maps over any algebraic closure.

Take m=⌈n√n⌉. Larger sources can be locally restricted. Partition each of the y and z alphabets into p=⌈m/2⌉ groups numbered from zero. With m−p=2t+d, d∈{0,1}, take t triples, d pairs and p−t−d singletons. The rectangles formed by pairs of groups have area at most nine. At least ⌊m/4⌋²≥m²/18≥8n² rectangles have area one. The middle inequality holds for m≥72.

Give each pair (a,c) a bin of capacity n. Place the nonunit rectangles, each as a whole, into any bin with sufficient room. If a rectangle cannot fit anywhere, stop and discard the remaining nonunit rectangles. Every bin then has at most eight spaces left. If all nonunit rectangles fit, the total remaining space is at most the number of unit rectangles because m²≥n³. In either case fill all remaining spaces with unit rectangles. In each bin label its n cells bijectively by b. Every used rectangle now determines one (a,c), and every used cell (y,z) determines (a,b,c).

For group indices i=i(y), j=j(z) use the G8a weights with a,c replaced by i,j, so the exponent is (x−i−j)². Sites 1 and 4 know the cell and emit ab and bc, killing unused cells. Site 2 looks up the rectangle (i,x−i), site 3 the rectangle (x−j,j), and each emits its assigned ac, killing invalid or unused rectangles. The unique zero-exponent choice x=i+j fits since 2p−1≤m. The surviving cells yield each desired coefficient exactly once. This proves the claim. An expanded layout stores O(m²) assignments and even naive placement costs O(m² n²) bin tests.

An independent Python 3.12 check counted residual spaces versus available unit rectangles, placing by increasing area then first fit. At n=144,145,149,157 respectively these counts were (186624,186624), (187585,190969), (206213,207025), (238933,242064). To reproduce with assertions enabled run the following from any directory.

```python
from math import isqrt
for n in [144,145,149,157]:
    m=isqrt(n**3-1)+1
    p=(m+1)//2
    t,d=divmod(m-p,2)
    g=[1]*(p-t-d)+[2]*d+[3]*t
    c=[g.count(a) for a in range(4)]
    tiles=[sum(c[i]*c[j] for i in range(1,4) for j in range(1,4) if i*j==v)
           for v in range(10)]
    rem=[n]*(n*n)
    for v in range(2,10):
        for i,gap in enumerate(rem):
            k=min(gap//v,tiles[v])
            rem[i]-=k*v
            tiles[v]-=k
    assert sum(rem)<=tiles[1]
    print(n,m,sum(rem),tiles[1])
```

The exact threshold for every small nonsquare is not asserted. G8's dense complex one-spare question remains outside these arguments.

## PI-11 · Independent review of the coordinator's proposed extension

I sign off on the communicated statement and construction for entrywise nonnegative arrays of total mass one and fixed limiting κ in (0,1). Here N=n³. Projection drops off-diagonal mass but preserves each valid atom. For one projected product term of mass M let v_i be N times its mass on valid atom i, and let u=Σ min(1,v_i). G8 gives NM≥(Σ√v_i)². Clipping first, then shifting mass between fractional entries to an endpoint, never increases the concave sum of roots when one chooses the smaller endpoint value. This gives the lower bound (⌊u⌋+√{u})² where {u} denotes fractional part. On each interval [k,k+1] this dominates the secant through k² and (k+1)², which dominates every other integer secant (2r+1)u−r(r+1). Summing over m² terms, use ΣM≤1 and subadditivity of clipping. The resulting overlap bound is continuous under unit-mass limits.

For each finite κ_n=m²/N choose r with 1/(r+1)²≤κ_n≤1/r², **allowing r to switch at a limiting boundary**. Mix the two endpoints with weights λ and 1−λ. In each bin (a,c) request ⌊nλ/r²⌋ cells of type r and ⌊n(1−λ)/(r+1)²⌋ of type r+1. Their combined count is the new capacity, with total ≤m². The E9a tile proof still works because m²/18≥8n² eventually. Allocate disjoint b sets of the indicated sizes within each bin, possible since λ/r+(1−λ)/(r+1)≤1. Sites 1 and 4 independently sum over the same set on each used cell. Give each resulting entry mass 1/N. A cell of size j contributes j²/N total mass and j/N overlap. Increasing one nonempty cell's weight to exhaust unused mass preserves the clipped overlap. This is implemented by scaling its site-1 column. If exact unit mass is required throughout, divide each approximant by its positive total via one site. The achieved overlap is within (2r+1)/n of λ/r+(1−λ)/(r+1), exactly the proposed affine bound up to rounding. No joint site operation is needed.
