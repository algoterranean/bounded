# E177 · Restart the position test after each actual payment

Cycle 177, E for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), any verifying answer, inclusive square. Paper arguments. No separation assumption or priority claim.

## E177a · Listed obstruction on a single compiled run

Conditional theorem under PB. Use [PI-157](../../proofs/debt175.md), [X175c](../X/cycle175.md) and [Z170c](../Z/cycle170.md). Fix valid e, unary k≥2, J≥1, D≥45+9 ceil(log₂ k), H≥4D and W≥2H, with an optional common polynomial logical observation. Put

    M = (k−1)(J−1)+1,   C = M(M−1)/2+1,   N = H+2D(C+1).

Allow a larger short cutoff. Use [PI-118](../../proofs/unknown95.md)'s list B through b. Either obtain the genuine batch or the following alternatives in one polynomial horizon.

* A protected scout preserves all e successes through b and on each long F reaches the first physical wall by t_F+D+2DC completed updates. Here p_F=n−D+1 and t_F counts completed logical updates at the first live scan of p_F.
* A long F incurs **all C positive payments on one trial**, ending by its own anchor time in logical updates, all triggered below p_F. Among these, J match one common listed key, possibly another word's, with its H left bits, observation and modular position, logical time and cumulative left-movement count. Their J positions and J counts are respectively pairwise more than W apart. Each is an actual near-full retreat as in PI-157. In particular this trial really pays at least C extra updates.
* An original success of slack <2DC pays after an exact key pair match, or J different paid pairs on original successes of slack <2DC match a common key. In the latter case the pairs are separated from the target and one another by more than W in some coordinate. These trials may differ. These successes are never counted as misses.

A missing launch with fewer than C payments on the listed branch, a repeated location on a nonincreasing step, or a needed product of C residue registers would refute the construction.

**Two position tests.** Use a single fixed prime P>W within a trial as in X175c for the three logical residues. Use Z170c launch and renewal tests with all keys available until payment C, disabling thereafter. Add the following second test, initially vacuous. Number epochs by payments already completed. During epoch i≥1 measure displacement relative to the position of the launch causing payment i. Match a key F only if F has an entry in epoch i's table and the measured displacement agrees with its stored displacement modulo a fresh prime P_i.

Build the epoch tables in increasing order. Simulate on each long F only up to its first logical visit to p_F, processing any payment due at that visit before testing the anchor, and stop tracking on a physical wall. For epoch i retain the words reaching payment i by that cut with no wall yet. Let q_Fi be its responsible launch on each such trajectory. All these launches precede the cut, hence

    d_Fi = p_F − q_Fi > 0.

Store d_Fi modulo P_i as F's entry. This computation uses only earlier epoch tables. Choose P_i avoiding divisors of all

    d_Fi − (q_Gj − q_Gi),    1≤j≤i,   q_Gj ≤ q_Gi,

over retained F,G. These integers are positive. There are ≤k²C exclusions for each epoch. By [Z115b](../Z/cycle115.md) polynomial prime sizes in the parameters and bitlength(b+2) suffice. If empty, disable launches for that epoch. At runtime on payment i the signed displacement from the responsible launch is in [−H,H] and known from the trajectory registers. Load its residue under P_i at the end of repayment. Discard the old relative register. Subsequent logical moves change the residue with visible input clips. No absolute coordinate conversion, advance knowledge of the input, or joint product of epoch moduli is needed.

**Why it works.** At F's first logical anchor before exhaustion the additional test necessarily passes for its own key, even at a payment boundary. The Z170c suffix trie and first-arrival proof deliver the wall through all subsequent renewals. A pre-wall halt gives the usual extension batch. The [R163a](../R/cycle163.md) deadline applies at the later aligned position, and D+2DC≤n. So a failed listed check requires C payments by the cut. On that F, if q_F,i+1≤q_Fi, this new paid position cannot equal *any* earlier paid position. Otherwise the triggering key's entry would have failed the exclusion against G=F. This is a restriction on consecutive **paid** launches, even with arbitrarily many unpaid plans between them.

Split at nonincreasing steps. Each strictly increasing run starts at a previously unseen position. If S distinct positions occur overall, a run starting at rank r from the left contains at most S−r+1 positions. The sum is at most S(S+1)/2. Thus S≥M, and J distinct positions match a common key. This walk estimate is sharp for the abstract rule, by listing successively longer terminal segments of the ordered positions. Their differences are nonzero multiples of P. The disjoint H-action logical intervals each include more than H−2D actual left moves by X175a, so cumulative counts differ strictly and also agree modulo P. The common key need not be F's own. No temporal work of another trial enters the debt sum.

When all listed checks pass use the guarded labelled search for lost successes as in [E166b](cycle166.md). On a loss pick a paid pair. An exact key pair suffices. Otherwise exclude the W-neighborhood of a differing coordinate against its key on all future trials via the fixed prime P, which exceeded W already. Reconstruct all epoch tables for each fresh P. After kJ trials pigeonhole on keys as in PI-157. Every success has at most C payments even when it leaves the training histories. The first scout outcome carries the usual guard converting a subsequently exhibited counterexample to a batch.

**Accounting and limitation.** Both work heads may independently move and write on every logical step, including simultaneous full-speed writes throughout each retreat. There is no test of hidden origins. Repayment alone freezes both heads, keeps both scanned trits, walks the input left δ≤2D updates and emits nothing. The original row and output on halt still use one update. Preprocessing replays each listed run through at most Q(b) logical actions per trial with polynomial checks. Epoch control costs at most 1+Σ P_i possibilities times the fixed products. Include complete 36-row tables, shifted halts, widths and marker. Set b before B as in PI-157, absorbing only polynomial factors in its bitlength. Given an FP first selector the guarded construction is polynomial. No internal correctness proof is inferred.

This exchanges PI-157's own-key feature for actual joint debt. [E174b](cycle174.md) instead insists on first visits. The parent fixed-clock note §6 concerns padding. The finite-state crossing argument in [Baschenis et al., p. 114:4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.114/LIPIcs.ICALP.2016.114.pdf#page=4) relies on functionality with no hidden mutable tapes. It gives no visit bound here. The changing offset test also need not be recognizable at the wall as a condition on the first anchor. Next test whether releases after a negative jump can recover debt while preserving a static trigger. PB ⇒ Many remains open.

**Control.** Python 3 checks the exact extremum of the finite walk obstruction on up to five positions. Earlier positions may be reused only on a strict increase. Expected E177 [1, 3, 6, 10, 15].

```python
from functools import lru_cache
def longest(n):
    @lru_cache(None)
    def run(seen,x):
        return 1+max((run(seen|(1<<y),y) for y in range(n)
                      if y>x or not (seen>>y)&1),default=0)
    return max(run(1<<x,x) for x in range(n))
vals=[longest(n) for n in range(1,6)]
assert vals==[1,3,6,10,15]
print("E177",vals)
```
