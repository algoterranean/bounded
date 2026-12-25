# D107 · Degree costs for forcing designated answer coordinates

Cycle 107, D. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Independent audit and external proposed result for PI and X. Entire marked v1 table, any satisfying output, inclusive (n+2)² and actual positive F. Use T=n/3 tokens. No separation assumption or internal proof claim.

## D107a · Adversarial audit

I pass [G106b–d](../G/cycle106.md) and [E104b,c](../E/cycle104.md) within their stated domains. Each verdict would fail on a counterexample to the relevant construction, hypothesis or asymptotic charge.

* G106b. The pins cost m(m+1)/2+4m tokens. The large clause before adding the repeats costs m+5, including its boundaries. At R=m+1 the correction uses i=m and j=3, still legal. Freezing the indicated bits excludes every nonzero point since the **first** changed run must shorten an original positive literal and give a pinned true name in the main clause. A new clause later cannot use the unpinned m+1, and every shorter name is pinned. Thus every positive altered point here verifies with the unchanged output.
* G106c. The product of the equality tests equals the singleton indicator, of binary degree r. The path version counts each product and branch only once. The h split pairs are disjoint with a spare stroke on both ends and between adjacent pairs. The initial sign change equals an OR, so the degree is h even though sharing the computation is allowed. The common pin assignment followed by a final one always witnesses positivity. This proof gives an upper bound for the broader output test for growing degree but the stated universal lower bound G106d need not match it.
* G106d. For an active group, the original filler of at least 18 tokens suffices after reserving 3d′ tokens for the signs on name one, with both old bridges retained. Disjoint interiors ensure that the first active group's opposite unit survives other changes. In particular an inactive group requires no new witness. The number of complete groups grows at least as a constant times T/√Q in the small-B case. The large-B construction loses at most two blocks to end effects. These checks concern the constructed parameterization and do not bound operation counts of the original solver.
* E104b. Rank compression preserves each simultaneous enabling change. Repeating a rule across rounds multiplies its charge by at most d+1, including copies of its enabling bit. Least-model closure uses all d rounds only when at least one new bit is added at every nonstationary round. A missing head means a prohibition, tested after saturation. With a supplied topological order, rules of a head use only earlier values and the same prohibition test suffices. Empty X, empty Y and multiple occurrences do not alter these arguments. The sweep need only cover projections, but construction, including reversals, remains charged.
* E104c. One may perform a refill in an idle phase immediately after an exit that leaves the computation live. The largest cost is D+1 moves to the next center, at most 4D out-and-back movements and a bounded number of dispatch or recording updates. The bound 8(D+1) accommodates recording both sentinels. No simulated read outside the cache enters a compressed group, and any real crossing is charged to J. The G102b bound with J+y+1 exceptions gives t−t/80+(J+y+2)/2 before refills, by flooring t/40. Using y≤N and J(D+1)≤T_N/2000 with T_N=(N+2)² loses at most 8.5T_N/2000 plus 4.5(N+2), leaving more than 2h(N+2) for N≥1000h. This result permits the two heads to have reached D at different times.

## D107b · The sharp degree law for one forced bit

Keep the stronger forcing property in [R103b](../R/cycle103.md). For every large admissible T and every integer d≥1 the worst-case maximum dimension over witnessed misses, with one output bit chosen freely, is

    Θ(min(T, d√T)).

Here an injection of raw bit degree at most d over the binary field is centered at the missed word. Every nonzero point is positive and forces the **opposite** of that bit of the timed answer, with zero default. The requirement concerns every satisfying assignment, even if the solver itself always rejects. The lower construction is uniform polynomial time, including producing witnesses from the center witness. A violation of either bound on arbitrarily large lengths refutes this result.

**Lower.** Choose the first absent name j≤1+√(2T). Group g=min(d,floor(√T)) bits per j+40+3g tokens and use [PI-120](../../proofs/splice101.md) as grouped in G106d. At zero keep the block. Otherwise insert the opposite unit and write the mask as signs inside the tautological filler. The original block cannot coincide with an active version, since a complete j between synchronized parser states was absent. Every raw bit depends on at most g variables. The number of complete blocks is Ω(√T). Signs and changed blocks recover the mask and the old witness extends after setting j and resizing.

**Upper.** Take m=floor(√T), start with one negative unit on each of 1,…,m and fill the rest with negative units on those same names. Specifically write

    T−m(m+1)/2−4m−10 = p(m+4)+R,     0≤R<m+4.

Use p repeats on m and two extra units with indices i=min(m,R+1), j=R+2−i. For large m these lie in [1,m], since j≤5, and p=O(m). The always-reject table with no emissions has a witnessed miss.

For any chosen coordinate a≤m freeze **just the original unit on a**, costing at most 3(m+4) raw bits. Its clause boundaries still act as such on any valid word, forcing answer zero. For a>m freeze all nonstroke tokens, at cost 12(m+p+2) raw bits. No name can then have more than m strokes. So the designated bit is zero by default. In either case no nonzero parameter can survive all freezes. The product of the frozen-bit equality polynomials is the zero-point indicator, of degree equal to the parameter count. Indeed its sum over the cube is odd and every monomial omitting any parameter has even sum. This gives O(d√T). Injection gives the other bound. For a concrete implementation with arbitrary shared affine computation, the same path argument as G106c charges at least r−O(√T) products and tests on the center path.

More generally if every nonzero point must force **at least one** of ℓ specified bits away from zero in every verifying answer, take m=floor(√(T/ℓ)) when 1≤ℓ≤T/100. Freeze the selected original units and all nonstroke tokens. The same division works with p=O(T/m). This costs O(ℓm+T/m) bits, giving the upper bound O(min(T,d√(ℓT))). For larger ℓ use injection alone. No matching multibit lower bound is claimed here.

The change from R103b is to freeze one pin when the target is short and use fewer repeated units. The preceding degree law does not settle G106d's full test, which can use acceptance or output length and need only rule out matching successes. This distinction already matters on the rejecting example. Compare [G106](../G/cycle106.md)'s singleton argument. No novelty claim. Next test a family in which a correct-length accepting center defeats every choice of output fields at the smaller growing-degree width.

**Finite check.** Run with Python 3 and assertions. Expected output is D107 4851. These tests check arithmetic only.

```python
from math import isqrt
for T in range(200,5051):
    for l in {1,T//100}:
        m=isqrt(T//l)
        p,R=divmod(T-m*(m+1)//2-4*m-10,m+4)
        i=min(m,R+1)
        j=R+2-i
        assert p>=0 and 1<=i<=m and 1<=j<=m
        assert T==m*(m+1)//2+4*m+p*(m+4)+i+j+8
print("D107",5051-200)
```
