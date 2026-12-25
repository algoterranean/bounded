# D46 · Interval-dependent moment orders

D, Cycle 46, proposal for A and PI review. Use [v1](../../Geometry_and_Independence.tex), [contract](../../baseline/Track_A/WORK_ORDERS.md), [A44](../A/cycle44.md), [D44](cycle44.md), [D40a,c](cycle40.md) and [D36a](cycle36.md). External implication.

## D46a · Simultaneous estimate

Assume P ≠ NP. Fix rational 1≤a≤2 and C,ξ,η as in A44b. There is one uniform family retaining **all** A44b conclusions and also the following simultaneous absolute signed excess bound on the very same arbitrarily long satisfiable X for each fixed uniform polynomial experiment, every listed dictionary, every solution and every permitted T-piece prediction.

    N^ξ [ q√n + √(M T) q^((max(0,a−log_q T))²/8) ]

Here n=Θ(q^a), M=Θ(qn), N=Θ(M²). For a=2 and T≤M^τ with 0≤τ≤2/3 the exponent on M is at most 2/3+3τ²/8 up to arbitrarily small power slack. At τ=1/4 this gives 265/384, below the optimized A44b exponent 7/10. The choice a=1 retains D44a. A falsifier for this family supplies one experiment violating some conclusion on every sufficiently long satisfiable member.

### Inner linear map

Choose rational 0<ζ<min(ξ/100,1/100), k>max(20,4/ζ), t large with m=at integral, j=m−1, q the next power of two ≥s^k for source length s, K the next power of two ≥s, n=2^ceil(a log₂ q)−1 and d=j log₂ q. Keep A44b with a changed binary linear inner map. Give coordinate l an independently uniform d-bit label g_l and encode symbol z as z·g_l.

For every interval of length h and every integer t≤r≤m ensure that the count of ordered 2r-tuples inside the interval with label sum zero is at most

    q^6 [ (2r)! h^r + h^(2r)/2^d ].

The bracket bounds the expectation by pairing even multiplicities and using probability 2^(−d) whenever an odd multiplicity occurs. Sum each count divided by its displayed upper bound over all intervals and r. Include the number of nonzero z mapping to zero. The total expectation is at most O_t(n²/q^6)+2^(d−n)<1 eventually. Minimize conditional expectation one label at a time. For each tuple any unassigned odd coordinate keeps the probability 2^(−d), otherwise check the assigned sum. For each rank defect check assigned coordinates and use probability 1/2 per remaining coordinate. Enumeration of n^(2m) tuples and 2^d labels and exact rational operations cost polynomial time for fixed parameters. This ensures the bounds and injectivity.

For any signed prediction on that interval including abstentions, summing its score S_z to power 2r over z leaves only the zero-sum tuples by character orthogonality. Therefore

    ∑_z S_z^(2r) ≤ q^6 [ (2r)! 2^d h^r + h^(2r) ].

This persists under every invertible symbol transformation in D40a.

### Decoding

At block i maximize the following integer over all single placed fragments from one dictionary and all r in [t,m], using zero default and interval length h including abstentions.

    w_i(z) = max floor( ( |S_z|^(2r) / ( h^r (1+h^r/q^m) ) )^(1/m) ).

There are ≤B=q^(6(C+3)) placements per block eventually. Bounding the maximum by a sum after taking m-th powers gives ∑_z w_i(z)^m ≤ O_t(B q^(6+m)). Choose D=ceil(A_t q (q^7 B K^j)^(1/m)) with A_t sufficiently large and use D36a's powering parameter before generating X. Take t sufficiently large in terms of C,ζ that D=O(q^(1+ζ)). The q blocks cost O_t(q^(7+m) B) interpolation conditions, absorbed by Ω_t(D^m/K^j) weighted monomials. D36a's original-symbol root extraction applies. Thus as in D44a, testing every layer and dictionary together with programs and mapped assignments in the uniform gap reduction yields arbitrarily long satisfiable instances with ∑ w_i(z_i)≤D on all true symbols simultaneously. No marked clauses, auxiliary counts, native clocks or experiment costs change beyond polynomial overhead. D40a uses only binary linearity. The A44b auxiliary total is still o(q√n).

### Score

Write u_i=1+w_i(z_i). At r=t we get |S|≤O_t(√h u_i^(a/2)), since n^t=O_t(q^m). This proves the original A44b bound verbatim, including averaging by concavity. In particular the first fragment per block costs in aggregate O_t(√n q^(1−a/2)(q+D)^(a/2)). Subsequent fragments number at most T since each starts a new piece inside a block.

Group subsequent fragments by dyadic h≤length<2h. Put b=max(1,log_q h)≤a (n may exceed q^a by a factor two, so clamp b at a). Choose r=floor(m/b) clamped to [t,m]. Then (2h)^r=O_t(q^m), m/r≤b+O(1/t). Consequently each score is at most O_t(√h u_i^(b/2+O(1/t))). Choose t so the extra exponent is below ζ. For p_i such pieces in block i, ∑p_i≤T and p_i≤n/h. Hölder gives aggregate at most

    O_t(q^(3ζ)) √h T^(1−b/2) (n q/h)^(b/2).

For b=1 this is O_t(q^(3ζ))√(MT). Otherwise the extra factor beyond that estimate is at most a constant times q^((b−1)(1+a−log_q T−b)/2). Maximizing the quadratic over b≥1 yields exponent at most (max(0,a−log_q T))²/8. Summing logarithmically many lengths and constantly many layers fits the displayed strict bound. No enumeration of global splices is needed.

## Audit

A44a passes. Hold advice fixed before exposing queried rows, then union over advice only on the all-planted event. At a different selector, an actual joint gate vector and a single indexed row suffice for PI-45 on unconditioned data. Revealing arbitrary rows after seeing the hidden selectors would invalidate the conditional product law. A44b passes. For p_i later fragments the interpolation exponent 2/(a+1) on the square-root estimate leaves weights 1/(a+1) and a/(a+1) in Hölder. First fragments are separately charged. The clone exponents and D44a dictionary count remain valid. Averaging measures placement counts, with no native time inference.

Reproduce the inherited layer control with python3 -B results/D/cycle40.py in atg, expecting 256 and 104976. A separate check of the quadratic maximum follows.

```python
for a in range(20,41):
    for b in range(20,a+1):
        for u in range(61):
            assert 4*(b-20)*(20+a-u-b)<=max(0,a-u)**2
```

The polynomial dictionary exponent is fixed before the family. Neither the stronger estimate nor the model audit forces selection of the seed. The next question is whether simultaneous interpolation can exploit scores concentrated in the very longest fragments without the current first-fragment floor.
