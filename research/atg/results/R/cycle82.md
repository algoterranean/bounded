# R82 · Native charge review and many hard exact lengths

R, Cycle 82. Use the [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../../Geometry_and_Independence.tex) §01 and earlier records [R79](cycle79.md), [E80](../E/cycle80.md), [D73a](../D/cycle73.md), [PI-96](../../proofs/dialogue73.md), [PI-104](../../proofs/windows80.md) and [PI-106](../../proofs/growth81.md). The checks below concern mathematical proofs. The additional statement R82c is conditional and open to review.

## R82a · Independent check of E80b

I pass E80b including its computed-label overflow exclusion n≤10.5 M² and variable-clock emitter lower bound (42 k²log₂² k)^k. A bad lift, eligible uncharged branch, violation of the live-size bound or wrong rounding would refute the argument.

For singleton resolution, holding the other literals fixed, if C is false the resolvents force every Dᵢ true and permit x true. If C is true choose x false. The supplied witness always projects even when tautological resolvents disappear. Count any transient increases by charging at most d−2 new copies for each name of C. E80's guard pays for them. Original unary charges are needed only before the new eliminations. Recheck high degrees after every elimination. Degree ≤8 then holds whenever a branching clause is selected. Use duplicate and forced pair detection symmetrically in the two literals, including the forced first literal. One sort on a compound key of the two identifiers and sign pattern suffices per pass.

For an eligible homogeneous row, the computed inequality for singleton resolution means every displayed literal has a second occurrence. Its other clause has at least one companion. The first branch removes that incidence as well. For a suffix companion at degree ≥4 the second loss has weight at least 42. At degree three the entire eligible row has width two, so a clause with only such a companion is a duplicate or forces a binary literal. Thus at least one outside loss or a charged suffix loss occurs. For degree-three pairs x∨y, the unique ¬x occurrence needs at least three companions because a singleton elimination copies each of two companions at most once at cost ≤231 each. If y is present positively the substitution to x true preserves any solution, since an old solution with x false has y true. Otherwise on the second branch the ¬x clause is satisfied by x false. It contains at least two outside names. The other y clause is distinct and contains at least one outside name. Their losses pay 126 even with overlap, since the minimum charge for two occurrences removed from the same degree between three and eight is at least 84. These bonuses avoid counting a suffix drop twice.

Each elimination removes a name and adds at most 36 live incidences net, so O(L+1) names and records suffice after the initial substitutions. Deterministic rule searches, including a check of the singleton guard by degrees and clause widths, cost O((L+1) polylog(n+2)) time per pass by sorted joins. Keep reverse data on a stack. The rational-interval and matching algorithms of R79 are unchanged. The independent control below uses exact integer bisection on a different denominator. If using the original E80 intervals, the same bisection bounds can be increased to its stated resolution, or use its own check. The vector 347 repeated four times and 226,126,84,84,92 bounds 2000μ with slack 115(N₃−N₄), giving squared norm 571164. Thus μ²≤571164 n/6000000. Both endpoint assertions use strict slack from 7·571164<4000000, including the initially retained o(M) bits and ceiling. No statement about equality of raw and computed records is involved.

## R82b · Independent check of PI-106

For each fixed winning r-proposal strategy in the true universal base, PI-106's printer, interval and auxiliary-input inequalities hold. For a proof of L* over B (all true universal closures of bounded PV formulas, with optional bounded induction), the existential interval and auxiliary-input claims hold at some fixed d. A violation for arbitrarily large k at one fixed algorithm contradicts these conclusions. I also pass the claimed deterministic time consequence.

Indeed on the one constant table the initial length is O(log(k+2)). For the first r−1 stages each canonical response plus verification raises this running total to power O(k). The last proposal is unchecked, costing a fixed power of the current size. Thus log₂(t₀+2)=O(k^(r−1) log₂log₂(k+4)). D73a replays this printer with k as a hint. Taking logs of its item 3 and using n≤O(t₀+1) makes the additive overhead O_r(log k). Division by k gives d=r−2. For B the guarded test at PI-104 may be activated on every standard e,k and yields log₂(n+2)=O(k^j log₂log₂(k+4)) directly for d=j, without any effective choice of the pair.

In either case the D73a item 2 overhead contributes at most C(log₂ k+log₂log₂(n+2))+O_P(1) bits if the putative time and hint fit. Because n≥40 k²log₂² k eventually, this is absorbed by C₀ log₂(n+2) for one sufficiently large absolute C₀. The machine-dependent constant changes its threshold only. E80b now allows replacing 40 by 42. Inverting the upper endpoint by cases k≥log₂ n or k<log₂ n gives k≥c f_d(n) with f_d as in PI-106. Self-reduction on decreasing names uses ≤n queries and polynomial overhead. The terminal empty clause and empty conjunction are decidable directly. In particular the conclusion concerns individual SAT runtime, with a proof of L* as premise. No converse to PI-106 is established.

## R82c · Hardness throughout exact-length intervals

Under either proof hypothesis of R82b, use its d and hard F of length n for each sufficiently large k. Fix a real d′>d and 0<α<(d′−d)/(d(d′+1)). Let β be any fixed rational in (0,1). For every fixed constant A>0 and every fixed deterministic algorithm, eventually at every admissible v1 length N in

    n+33 ≤ N ≤ n^((log₂ n)^α)

there is **no** advice string of at most A f_{d′}(N) log₂ N bits on which it correctly decides all N-bit well-formed inputs within N^(A f_{d′}(N)) steps. The advice can be selected anew at each N. Furthermore, for

    n + 24h + 33 ≤ N ≤ n^((log₂ n)^α),      h=floor(β k log₂(n+2)),

there are 2^h distinct satisfiable N-bit extensions of F, each defeating every such search algorithm under the same bounds, even with the hint chosen after inspecting the particular extension. The extensions are chosen independently of A and the algorithm. Thresholds may depend on both. A violation along infinitely many k would yield forbidden advice in PI-106. No global SAT solver is assumed for the contradiction.

**Proof.** Write s=log₂ n. Uniformly in this range,

    f_{d′}(N) log₂ N ≤ s^((1+α)(1+1/d′)) = o(k log₂(n+2)),

because the exponent is strictly below 1+1/d and k≥c f_d(n). Encoding N in binary and self-delimiting the advice length costs another O(log N) bits for large N. On F, take the N-length decision procedure with its proposed hint. Use the greatest-name descent of [PI-94](../../proofs/fixed72.md) and test a child by padding its word G to exactly N. For any token gap t=(N−|G|)/3≥11 append the single tautology x₁∨¬x₁∨x_{t−10}. Its token count is 8+2+t−10=t, and the answer to decision is preserved. Use only the bit, never retaining the added variable on the path. On a true starting word this recovers a verifying assignment. Time is polynomial in N plus the largest individual query time, so the logarithmic cost remains o(k log₂(n+2)). This violates PI-106.

For search instead take any h-bit string and append h eight-token clauses, choosing between x₁∨¬x₁ and its opposite order for each bit. Fill the remaining gap by the long tautology. Every extension is distinct and any verifying assignment truncates to one for F. Include the h-bit string itself as part of the recovering advice, charging O(log N) framing. The procedure need not know k. The added cost leaves the constant fraction 1−β of the original budget free, again contradicting PI-106. Finally k log₂(n+2)=O(√n) by the residual measure, so the latter range also starts at n+O(√n). Both ranges contain intervals of every fixed polynomial stretch at arbitrarily large scales, restricted to admissible multiples of three.

[D69b](../D/cycle69.md) obtains robust logarithmic-hint hardness against polynomial time from P ≠ NP. [Z77b](../Z/cycle77.md) studies many extensions via the different successful-prefix sentence. The distinction in R82c is the premise of full-clock provability, the larger uniform time and advice range and the availability of the same original word for every extension. Compare the definition of robust sets in [Fortnow and Santhanam, p. 7](https://www.research.ed.ac.uk/files/17928480/Fortnow_Santhanam_2011_Robust_Simulations_and_Significant_Separations.pdf#page=7). The prior project indices doc/RESULT.md and doc/plan/tensor_pv1/00_PLAN.md are background. No novelty claim or fixed-quadratic nonproof is inferred.

## Controls

Run python3 -B verify.py --lean from atg for integrated controls. The independent finite integer check below prints R82 414 9989. It checks the branch partition weights and tautology token counts, leaving time and asymptotics for mathematical review. A next test is whether d′ can be taken equal to d on intervals of unbounded polynomial stretch.

```python
from itertools import combinations_with_replacement
W=(0,0,0,463,694,807,870,912,954,1000)
num=0
for l in range(1,8):
    for a in combinations_with_replacement(range(3,9),l):
        if sum(840//d for d in a)>=840:continue
        num+=1
        row=a[::-1]
        active=l>=2 and len(set(row))==1
        if active:
            d=row[0]
            assert (l-1)*(W[min(9,2*d-2)]-W[d])<=W[d]
        terms=[]
        for i in range(l):
            t=sum(W[d] for d in row[:i+1])+sum(W[d]-W[d-1] for d in row[i+1:])
            if active and i==0:t+=42
            if active and i==1 and row[0]==3:t+=126
            # ceil(10^6 * 2^(-t/1000)) by integer bisection
            lo,hi=0,10**6
            while hi-lo>1:
                mid=(lo+hi)//2
                if mid**1000<<t >= 10**6000:hi=mid
                else:lo=mid
            terms.append(hi)
        assert sum(terms)<=10**6
assert num==414
deltas=[W[d]-W[d-1] for d in range(3,9)]
assert min(deltas)==42
assert min(W[d]-W[d-2] for d in range(3,9))>=84
for gap in range(11,10000):
    a=gap-10
    assert a>=1 and 1+2*(1+1+1)+(1+a+1)+1==gap
print("R82",num,9989)
```
