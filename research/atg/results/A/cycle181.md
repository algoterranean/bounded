# A181 · A probe budget charged to actual input travel

A for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), complete marked [v1](../Z/cycle32.md), any satisfying output, inclusive quadratic deadline. Paper arguments. No priority or separation assertion.

## A181a · Audit of [E177a](../E/cycle177.md)

Independently verified mathematical result. I pass the epoch argument. The responsible launch for payment i occurs during epoch i−1. Its position and final relative displacement are available before the next decision, including when the first scan of the anchor is pending. At construction that payment is determined by the earlier tables. Loading the displacement under the new prime on the last repayment row therefore needs neither a hidden wall test nor the old absolute position in the new modulus. If a subsequent paid launch on a listed trajectory repeats an earlier paid position weakly to the left of the preceding one, its relative offset is one of the excluded nonpositive integers. Each stored displacement is positive. Thus every weak decrease starts a new increasing run at a new rank. With S ranks, summing the available run lengths gives at most S(S+1)/2 payments. Above the stated triangular bound the fixed residue and pigeonhole principle give J positions of a common key. Its left counts differ since the charged intervals are disjoint and contain actual left moves. The absorbed state allowance grows by a sum of prime sizes. A repeated rank after a weak decrease or a circular construction of a modulus would refute this check.

One cannot simply use the *last* relative residue to justify [R178a](../R/cycle178.md). An off-list word could have reached its true anchor earlier, under another relative modulus. E177a's offline guarantee only covers the listed visits. Below I replace the epoch tests with a dynamic condition guaranteed at the first visit to **every** position. It allows repeated sites under a quantified travel cost.

## A181b · One run with separated sites or repeated deep excursions

Conditional theorem. Assume PB. Use [R178a](../R/cycle178.md)'s parameters k≥2,r,D,H and [PI-118](../../proofs/unknown95.md)'s list B. Fix unary J≥1 and W≥2H. Put

    s=(J−1)²+1,  C=(k−1)s,  B₀=2DC,  cutoff ≥ H+2D(C+1).

Take one polynomial horizon in all initial parameters, allowing larger unary cutoffs. Obtain a batch, the R178a old-success alternatives with slack <B₀ and spacing >W, a protected scout with R178a's universal gate and new B₀, or this listed obstruction.

One actual missed F pays s times on **its own key in one compiled run**, by its logical first anchor visit, at positions strictly below p_F. Each is a [PI-157](../../proofs/debt175.md) retreat, with the H-bit context of F and displacement left by more than H−2D over H logical updates. Either J paid sites are pairwise more than W apart, or a single paid site occurs at least J times and between consecutive such launches the input goes at least W+1 cells to its left. The positions all differ from p_F by more than W. In particular the s launches cost ≥s actual extra updates, and the input makes ≥(s−1)(W+1) actual moves between the first and last. This assertion concerns the unmodified scout before offering service. A missed first visit, false early gate, undercharged return or listed loss without this many own-key payments would refute the theorem.

### A dynamic filter with a first-visit guarantee

Let x be the logical input position, including the left sentinel at zero. Maintain a counter z starting at zero. On every true logical move from x to y update

    z' = min(W, max(0,z+x−y)).

Permit launch or renewal on the next scan only if y=x+1 and the **old** z was zero. Preserve this flag across payment steps. There is no initial launch at zero. Compare [E174b](../E/cycle174.md), where rank increases certify real first arrivals. Here all first arrivals to positive positions are enabled, with extra activations allowed. Indeed z never exceeds the true deficit of x below its historical maximum. Each new record must follow a step right from deficit zero.

If y is enabled and a previous position at time i was ≥y, some position since i was ≤y−W−1. Otherwise from i through the predecessor of y one has z≥y−x, by induction since y−x≤W throughout, contradicting z=0 at x=y−1. Hence any two enabled visits at the same residue modulo P>W are separated by ≥W+1 actual input moves. At distinct positions this follows from their distance alone. This is a guarantee under arbitrary reversals, stays and visible clips.

### Combine with the uniform gate

Give every long entry its own budget of s payments. Use the static matches and physical suffix gate of R178a with P>W. Also impose the dynamic filter. Consume one credit at an actual payment from the key of its last launch. As in PI-157 simulate unrestricted vectors on long B first. At most 1+(k−1)C vectors occur since each change consumes a credit. On an absent lookup finish the repayment, disable all keys and refuse service. The gate demands the matching key still have credit, with the same incoming-state convention as R178a.

On every passing positive the key was available at the first logical visit to its own p=n−D+1 if the physical wall had not already been seen. The extra filter holds there. A pending repayment has priority. The [Z170c](../Z/cycle170.md) suffix rule keeps the true outward leg intact, since restricting optional later renewals cannot remove the confirmed true path. Within D logical moves the wall is reached unless a halt supplies the extension batch. No payment can start on this short leg. Therefore T<Q(n−3−Δ)+D+B₀ and T+2r(n+1)+n+2≤Q(n), by R178a's gap estimate and D+B₀≤n. The same proof gives gate passage on each listed F with credit at its first visit. A prior physical wall before that visit would also preserve its credit test if still enabled. In fact no earlier launch can target that far, since it begins strictly below p.

Under no batch a listed gate failure thus consumes all s credits of F by the cut, on one trial. The counter argument gives the travel bound. Fewer than J sites force J visits at one by s>(J−1)², with distinct H-update intervals. If listed checks pass, test for a lost old success through b as in R178a. At most C payments delay the run by ≤B₀. Retain a paid launch from a lost success. At equality of positions take the exact alternative. Otherwise exclude the W-neighborhood of this position against that key on all future trials, using [Z115b](../Z/cycle115.md). With (k−1)J trials one key repeats J times unless an earlier alternative already holds. These old successes may repeat and their debts are never added across tables. The same proof permits R178c's extra static checks with its increased trial count.

### Amortization and scope

For any prefix of one execution with V actual logical input movements, the inserted delay is at most

    2D (k−1) min(s, 1+floor(V/(W+1))).

Indeed each paid key's responsible launches have that spacing, and the bound includes any partial payment. Both work tapes can move and write simultaneously on every logical step. During payment the stationary work heads preserve both trits, the physical input walks back and no output is issued. The flag, counter, sparse credit vector and all trie lookups use fixed products polynomial in the unary data and bitlength(b+2), including 36 rows, destination widths, both halts and marker. Full preprocessing charges each listed simulation and guarded query through the polynomial horizon. [Aho and Corasick, Lemma 3 and §6](https://www.cin.ufpe.br/~paguso/courses/if767/bib/Aho_1975.pdf#page=5) cover the forward suffix transitions. Z170c supplies the reversal argument. The parent fixed-clock note §6 uses padding. Here no input is lengthened for the scout.

For an FP selector the guarded conversion uses [Z170d](../Z/cycle170.md) with the added registers. No internal proof of the combined result is inferred. This bounds inserted delay per actual input travel. Even one uncompensated step can still lose a final-update acceptance. Recovering the delay from long trips or certifying that a prior modulus was applicable on an arbitrary passing input remains open.

**Control.** Python 3 checks every length-eight walk on four clipping budgets with left stalls. Expected A181 26244. It tests the filter alone.

```python
from itertools import product
total=0
for W in range(1,5):
    for steps in product((-1,0,1),repeat=8):
        x=z=peak=0
        walk=[0]
        launches=[]
        for t,d in enumerate(steps,1):
            y=max(0,x+d)
            alarm=(y>x and z==0)
            z=min(W,max(0,z+x-y))
            walk.append(y)
            if y>peak:
                assert alarm
                peak=y
            if alarm:
                for i,p in launches:
                    if p>=y: assert min(walk[i:t+1])<=y-W-1
                    if (p-y)%(W+1)==0: assert t-i>=W+1
                launches.append((t,y))
            x=y
        total+=1
print('A181',total)
```
