# G88 · All private budgets at the four-site collision

G, revision 1 for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [claim record](../../baseline/Track_A/CLAIM_TEMPLATE.md). External finite mathematics. Use [G85a](cycle85.md) with uniform independent r-bit x,y,z, four labeled sites initially holding yz,xy,xz,yz and requiring ab,ac,ac,bc simultaneously for a fixed bijection chosen before the input. The fixed schedule, sender and single recipient per bit are public. Payloads may depend on prior views. Arbitrary local caching and computation are free. All converse bounds allow independent-of-input random tapes by fixing them before the analysis and averaging afterward. No complexity premise.

## G88a · Uniform approximation, including bounded residual width

Write P(r,C) for optimal success over bijections and protocols with at most C private deliveries, r≥1 and C≥0 integers. Put N=2^r, K=2r−C. **Except when K=3h+1 for an integer h≥0 with r≥2h+1**, the affine optimum of [G85a](cycle85.md) is exact,

    P(r,C) = 2^(−ceil max(0,r−C,K/3)).

In the exception write V=r−2h−1, v=floor(V/2), w=V−v, λ=2^(w−v), L=floor √(N/λ), ρ=L/√(N/λ). Then

    max(2^(−h−1), ρ³ · 2^(−h−1/2)) ≤ P(r,C) ≤ 2^(−h−1/2).

Thus the best upper bound displayed here has relative shortfall (upper−actual)/upper ≤ 3√(2/N) uniformly in C. In particular along **every** sequence of exceptional budgets with r tending to infinity the nonlinear advantage factor over affine tends to √2, even if V stays zero. A violation at any width, including a failed packing, falsifies the claim.

**Upper bound.** G85a gives d=−log₂ p≥max(0,r−U,(r−V′)/2) for the actual recipient totals U into {1,4} and V′ into {2,3}. Thus d is at least the next half integer (including integers) at or above max(0,r−C,K/3), since U,V′ are integers. This already matches the affine construction unless K=3h+1 and r−C≤h, equivalently the exception above. There one needs U≥r−h to beat affine, so V′≤V.

**Construction.** Take a=x. Split x into a high class g of h bits and a suffix of r−h bits. Site 2 sends the suffix to 1. The crucial requirement is that on successful cells the class is inferable from y,z alone. This permits reusing the *full* y,z alphabet across classes instead of tensoring [PI-111](../../proofs/nonlinear87.md) on a possibly tiny residual alphabet with h earlier blocks.

Partition the first λL² values of y into L equal groups of size λL. Partition the first λL² values of z into λL equal groups of size L. Index the latter by (j,t) with 0≤j<L and 0≤t<λ. For class g connect y-group i to

    ((i+d) mod L, t),    g·2^v ≤ d < (g+1)·2^v,     0≤t<λ.

All classes are edge-disjoint because 2^(h+v)≤L. Each class separately has y-degree 2^w and z-degree 2^v. In class g assign a distinct c to each of its L·2^w≤N edges, and a distinct b to each of the λL²≤N cells within each edge. This injects covered pairs (y,z) into (b,c) for that class. Extend to a permutation by matching remaining pairs in lexicographic order. The construction is fixed before the draw. The same c labels may be reused across classes because x is itself a.

Site 4 sees y,z. On any covered pair it can identify the unique class and edge, emit b,c and send its two local edge indices to 2 and 3 using w and v bits respectively. These are fixed private slots with defaults outside the cover. Each recipient knows x and its own incident vertex, so recovers the same c when the class matches. Site 1 sees y,z and the suffix, hence recovers a,b on that event. Total cost is r−h+w+v=C. Each x has L·2^w·λL² covered cells out of N². Substitution gives the claimed ρ³ factor, and 1−ρ³≤3√(λ/N). No native output cost follows.

## G88b · Exact finite formula at the smallest exceptional budget

For every h≥0 let r=2h+1 and C=h+1. With N as above define

    f(j)=min(N,floor(j²/4)),     M=ceil(2√N).
    P(r,C) N² = max over 0≤k≤floor(2N/M) of
        kN + u f(M−1) + f(t),    (u,t)=divmod(2N−kM,M−1).

Here k is integral. A different optimum at any h falsifies the formula. For r=1,3,5,7 the numerators over N² are 2,20,170,1410 respectively.

If a delivery goes to site 2 or 3 then U≤h, giving at most affine success. The affine bound is attainable with V′=0 by G85a at d=h+1. Thus optimize with V′=0. At each fixed x, site 2 partitions y by its output ac and site 3 partitions z likewise. A common output with class sizes k,l permits at most min(N,kl) successes by injectivity since only b is undetermined. This is at most f(k+l). The sum of all perimeters k+l is at most 2N. Maximize the sum of f over an integer partition of 2N, filling unused budget if needed.

No part above M is needed since f saturates there. Fix the number k of M parts. On 0 through M−1 the successive differences of floor(j²/4) are nondecreasing. Moving one unit from a smaller positive part to a larger unsaturated part cannot lower the sum. Concentrating leaves precisely u parts of M−1 and the remainder t. This proves the upper formula.

To attain that partition, split each part into two integers as equally as possible. Orient the odd parts equally often in each direction, possible since the sum is even. The resulting pairs (k_j,l_j) satisfy Σk_j=Σl_j=N and min(N,k_j l_j)=f(k_j+l_j). Partition z into groups of sizes l_j and y into cyclic intervals of sizes k_j, allowing empty groups. In class g of x translate **all** y intervals by g·N/2^h modulo N. For each fixed j the translates are disjoint since k_j≤ceil √N≤N/2^h. Pair groups with matching j. Use a different c for each nonempty rectangle within the class (there are at most N) and cover its first min(N,k_j l_j) cells by distinct b. Complete as in G88a. Site 4 identifies the class and outputs b,c on covered cells. Site 1 receives the suffix of x from 2 as before. Sites 2,3 need no messages because each knows the class and its own group, hence the label c. This attains all counted cells simultaneously.

## G88c · Independent audits

**PI-111 passes.** G88a gives the stated limiting upper and lower bounds at h=0. Independently, in the proposed cyclic construction L≥2^v, K≥2^w in its notation, so assigning consecutive partners never repeats a neighbor within a vertex. The opposite degrees differ by at most one and are bounded by the integral quota. Each cell index fits inside b. The special case r=2 needs separate rounding. If V′=1 and U=2, fix x and exchange sites 2 and 3 and y,z if necessary. The unmessaged side partitions four symbols by ac. For the other side at most two guesses per symbol give list mass ≤8. On group sizes 2,1,1, min(4,2k)−k≤2, so there are at most ten successes at each x. With fewer groups the cap gives eight and with four groups the list mass gives eight. The proposed lists include the double group twice and each singleton three times, giving 4+3+3 covered cells. Only the receiving side needs to distinguish two guesses. The other x bits go from 2 to 1. At r=1 the exact count agrees with G88b. This reproduces every assertion of [PI-111](../../proofs/nonlinear87.md).

**[E86b](../E/cycle86.md) passes.** With (a,b,c)=(y,x,z), each of the four sites can reconstruct the full triple from its initial and required words. So can each group in the partition 14,2,3. On success every initial entropy is at most 2r and every terminal entropy at least 3r−d. For either partition, sum the increases of the retained views. One private bit contributes at most one and a broadcast contributes at most the group count minus one because its sender's group knows it. Thus C+3B≥4(r−d) and C+2B≥3(r−d). Fixing independent coins first preserves the corresponding probability upper bound. For integer s, on the r−s guessed positions all four simultaneous guesses impose the same parity constraint per position. On an exact position, a broadcast x⊕y benefits 1,3,4 and a private z finishes 2. On a pair the proposed three broadcasts allow 1,4 to recover both x bits, 2 both z bits and 3 both y bits from the partners they initially know. For B≤s private cost is 4s−3B. Each next broadcast replaces two private messages until only a possible unmatched coordinate remains, where one last broadcast suffices. This gives exactly max(0,4s−3B,3s−2B), including s=0 and odd s. The conclusion concerns the fixed recoding. G88a permits a change of recoding.

## Comparison, cost and test

[El Rouayheb, Sprintson and Sadeghi, §III, Lemma 1](https://arxiv.org/pdf/1002.1465#page=2) is the broadcast counting comparison for E86b. [G5](geometry.md) is the exact private task with free bijection. The new packing uses the lists from PI-111 but coordinates different high classes of x, with a sharp finite optimization when no list bits remain. No priority claim. The protocol tables can be built by enumerating at most N³ triples, using polynomial time in N and O(rN³) bits of explicit lookup storage. Counting a full table as free is specific to this communication model. The exponent and finite formula concern neither ePK verification nor ordinary v1 execution, which allows any satisfying answer at the inclusive quadratic deadline. [E86c](../E/cycle86.md) still rules out presuming four private memories on the native machine. No PV₁ or NoRef₂ consequence. Next test whether the optimal simultaneous list packings for fixed V>0 coincide with their per-x integer relaxations.

Python 3.10+ with assertions. The control tests disjointness and both degrees through r=8, size bounds through r=32, then independently checks the finite maximum against unrestricted perimeter partitions. Expected pairs are (2,2), (8,20), (32,170), (128,1410).

```python
from math import isqrt
for r in range(1,33):
    n=1<<r
    for h in range((r-1)//2+1):
        V=r-2*h-1
        v,w=V//2,(V+1)//2
        b=1<<(w-v)
        L=isqrt(n//b)
        assert (1<<(h+v))<=L and b*L*L<=n and L<<w<=n
        if r<=8:
            edges=set()
            for g in range(1<<h):
                rows=[0]*L
                cols=[0]*(b*L)
                for i in range(L):
                    for d in range(g<<v,(g+1)<<v):
                        for t in range(b):
                            j=b*((i+d)%L)+t
                            assert (i,j) not in edges
                            edges.add((i,j))
                            rows[i]+=1
                            cols[j]+=1
                assert set(rows)=={1<<w} and set(cols)=={1<<v}
for n in (2,8,32,128):
    m=isqrt(4*n)+1
    f=lambda i:min(n,i*i//4)
    a=[0]
    for t in range(1,2*n+1):
        a.append(max(f(i)+a[t-i] for i in range(1,t+1)))
    def value(k):
        u,v=divmod(2*n-k*m,m-1)
        return k*n+u*f(m-1)+f(v)
    assert a[-1]==max(value(k) for k in range(2*n//m+1))
    print(n,a[-1])
```
