# D195 · Sharp cost of public formula-independent suffixes

D for independent review by PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), inclusive Q, either work head arbitrary, any verifying answer. No separation hypothesis. Compare [A99](../A/cycle99.md), [D101](cycle101.md), [R178](../R/cycle178.md) and [D94b](cycle94.md). The parent repository's replay arguments do not require preservation of each tagged answer length. The elementary sequence count is in the tradition of [Flajolet and Sedgewick, §I.3, compositions](https://nzdr.ru/data/media/biblio/kolxoz/M/MAc/Flajolet%20P.%2C%20Sedgewick%20R.%20Analytic%20combinatorics%20%28free%20web%20version%2C%202008%29%28821s%29_MAc_.pdf#page=53). All counting arguments below are direct. No novelty claim.

## D195a · Remove the unchanged-maximum condition

For every valid e, unary k≥1 and any fixed public list of k distinct equal-width tautological suffix CNFs of raw length h=O(log(k+2)), compile k tables. A supplied witnessed miss F of length n on table i gives either k distinct original misses or a witnessed Y=F followed by suffix i such that e misses Y or succeeds strictly after Q(n). Thus PB at Q gives k distinct outcomes through a single polynomial via 2k tables and pigeonholing. In this last application take the list length 2k and retain only k outputs. The stronger premise with deadline Q(n+h) on the compiled run forces genuine misses, with the same pullback. No promise about the original maximum name, input walk or emission times is required. A missed projection, added update or duplicate Y from different suffix indices refutes this result.

Simulate e with A99's virtual suffix at the first right-sentinel scan, retaining its offset through all returns. Let d be the largest suffix name, taking d=1 for an empty suffix. Until this scan emit literally and count emissions saturated at d. Also track min(v,d) where v is the largest original name. Keep the longest seen aligned run of stroke tokens capped at d, with a stack of up to 3d raw bits immediately left of the head. Append on a right departure from data and truncate on a left move into data, dropping oldest bits on overflow. Hold at stays and wall stalls. Count a run whenever the suffix on a right crossing consists of that many complete aligned strokes, using the physical coordinate modulo three. Every such detection is sound. Every block of at most 3d bits is present on first crossing its far endpoint from the start, since after the last departure from its left endpoint in that crossing the walk remains within the block. Thus at the first right wall v is known exactly if v<d. If v<d suppress emissions beyond v there and subsequently, including emissions on halt. Else copy as before. There is no output delay, extra verification or extra work-tape use. The new state factors are polynomial in h times 2^O(h). The compiler fills all 36 rows and shifts both halts with recomputed widths in polynomial time in full marked size and k.

If e succeeds on Y within the tested bound, its first v bits solve F. Hence a failed projection requires an excess bit at v+1 before the first wall scan, including possible halt without such a scan. The original F extended by one through k copies of the unit at v+1 opposite this bit yields k distinct positives with the supplied witness extended accordingly. All runs agree up to the emission because the boundary has not been read. If the emission falls beyond an extension's own deadline, there was still no earlier halt there. This remains true after arbitrarily many returns before first reaching the wall. The empty conjunction works too. Suffix witnesses extend by zero. New words have length O((n+1)(k+1)+h), and verification of all runs uses polynomial time. FP selection transfers to FP postprocessing. No selector follows from bare PB.

## D195b · Quantitative bound and obstruction

Let A_j count j-token v1 CNFs with all clauses tautologies, including A₀=1. Let H(k) be the least j with A_j≥k. Then

    3H(k) ≤ 4 log₂ k + O(1)
    lim 3H(k)/log₂ k = 3/log₂ λ,   λ = sup_{j≥1} A_j^(1/j).

This is the exact optimal width 3H(k) for fixed public equal-width suffixes preserving positivity on every positive word, even allowing arbitrary output projection. Indeed every such suffix is a well-formed CNF and must be tautological. Otherwise choose an old formula consisting of units forcing all its names to a falsifying assignment. Conversely use D195a. For distinct variable widths bounded by j tokens the upper count is at most (j+1)λ^j, hence the asymptotic coefficient cannot improve. This excludes sublogarithmic debt in this coding route alone.

For the explicit estimate use one clause starting with opposite literals on name one and then any literal sequence. The number a_t of sequences with t tokens satisfies a₀=1, a₁=a₂=0 and a_t=2Σ_{s=0}^{t−3}a_s for t≥3, since each part of size at least three has two signs. Thus a_t=a_{t−1}+2a_{t−3} for t≥4. With z=2^(3/4) one has z³<z²+2, so induction from t=3,4,5 gives a_t≥c z^t for t≥3 with c>0. We have A_{t+8}≥a_t. Also λ≤8 by raw coding. For any fixed j with A_j>1 concatenate r=ceil(log k/log A_j) independently chosen tags. Their equal-width cuts give A_{jr}≥A_j^r. Taking the infimum of the coefficient bounds and using A_j≤λ^j proves the limit without a regularity assumption. Enumerate raw words up to 3H(k) and test syntax and opposite signs per clause to obtain the optimal list in polynomial time. The negation requires a smaller public list width or failure of one count bound.

The original deadline loss is still 2h(n+2)+h². [D101](cycle101.md)'s short branch and large cutoff may be retained by enabling suffix and trimming only at the first long wall. Pre-wall excess is handled on the original long input. The result reduces the coefficient 9 to at most 4 but leaves the logarithmic order necessary in this route. It motivates redirecting effort away from suffix coding. [D97b](cycle97.md) already gives robust simulations under failure of Many. Even unconditional Many supplies only existentially many errors. It is compatible at the level of implications with a single FP selector and with an internally verified selector. No exclusion of either selector, or fixed PV₁ nonproof, follows here.

## Finite control

Python 3 checks the recurrence bound and exact detection of capped run maxima on walks with reversals. The run test uses single tokens as letters.

```python
from itertools import product
a=[1,0,0]
for t in range(3,81):
    a.append(2*sum(a[:t-2]))
    if t>=4: assert a[t]==a[t-1]+2*a[t-3]
    assert (16*a[t])**4>=2**(3*t)
count=0
for w in product('01',repeat=5):
    for steps in product((-1,1),repeat=8):
        for d in (1,2,3):
            x=seen=0
            s=''
            for step in steps+(1,)*5:
                if x==5: break
                if step>0:
                    s=(s+w[x])[-d:]
                    x+=1
                    seen=max(seen,len(s)-len(s.rstrip('1')))
                elif x:
                    s=s[:-1]
                    x-=1
            assert seen==min(d,max(map(len,''.join(w).split('0'))))
            count+=1
print('D195',count)
```

Expected D195 24576. Finite tests do not establish the asymptotic or native simulation claim.
