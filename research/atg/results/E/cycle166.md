# E166 · Actual retreats behind a failed forward probe

E, Cycle 166 for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), ordinary marked [v1](../Z/cycle32.md), unrestricted positive CNF, inclusive Q(n)=(n+2)² and any verifying output. External mathematical arguments. No separation assumption or priority claim.

## E166a · Releasing an uncertified probe

I pass [R163a–c](../R/cycle163.md) with the stated first-visit and live-path conventions. At a token cut a sign or a stroke tail can always be finished with at most six more bits. The new true literal cannot harm prior complete clauses. An early halt shared with longer completions gives either a timeout or an incompatible final length. Descent in R163b requires a *timing* error and the constant radius need only hold at the end of descent. In R163c the first arrival at the chosen frontier has the necessary left cache. A renewal must never turn back from a still-unvisited farther goal. Meeting during a return uses the pending virtual move. A physical offer observes the unexecuted next row and preserves the final possible emission.

Here is an unconditional modification. Fix D≥1 of logarithmic size, H=4D, unary C≥1 and a polynomial-state monitor specifying authorizations on logical rows. For every valid e there is a polynomial compiler performing every logical action as in R163c, without making offers and **without** the scan-tree test. Each original halt is delayed by exactly the sum of at most C positive debts δ≤2D. Each debt is paid on the spot. A missed logical action, larger delay or debt without the following measured interval would refute the assertion.

Use R163c's H-cell left cache and gap. Renew only on a monitor authorization with the required cache, before the first physical right scan, when x<p+D, and when a pending outward target, if any, is strictly smaller. Here p is the logical position and x the physical position. When together without a plan just follow e. Upon authorization from p₀ reset a timer. Move physically right to p₀+D or the wall if nearer, then left to meet, using R163c's crossing adjustment. At wall arrival disable further launches. Keep simulating e with its actual two work tapes and output, including all simultaneous writes, clips and halts.

If the latest plan has lasted H logical updates, its run is still live and x>p, pay δ=x−p physical updates holding work scans fixed, suppressing output and walking the physical input left to p. Process the pending logical row from equality, including any fresh authorization, unless this is the C-th payment, in which case follow e literally after paying. The timer check precedes any new authorization there. A logical halt costs no restoration. Before any payment the last launch's left cache and the scanned data suffice for the H updates. On the last left move use the extreme stored cell if needed. Extra payment movements advance no logical register.

Write p₁ for the logical position after that interval. The physical position at payment is ≤p₀+2D−H, since the head turned by p₀+D, and meeting or clipping at zero would have ended the interval. Thus

    0 < δ ≤ 2D−H−(p₁−p₀) ≤ 2D.

In particular fewer than 2D units of rightward displacement plus stays relative to full left speed were used (a right contributes two and a stay one). The charged H-step intervals are pairwise disjoint in logical time. The left cache and gap require 2^O(H) states with the finite timers and monitor in product. Work origins are never tested.

## E166b · One list with timely physical scans or actual retreats

Assume PB. Fix any valid table e of marked length m, unary k,J≥1, any other unary resources, and any fixed polynomial-size passive logical observation, including current scans if desired. Put

    D=45+9 ceil(log₂ k),  H=4D,  C=k+J,  N=2DC+2D.

Choose a polynomial b in the parameters dominating PB on the required table budget before constructing the [PI-118](../../proofs/unknown95.md) list B. It can include later polynomial wrappers of the table below. Use R163a on each F∈B of length n≥N. Its anchor is the pair (p,t) for logical position p=n−D+1 and completed updates t before the first live scan there. Record its observation as well. All horizons below, including guards, are polynomial. Either get k distinct witnessed failures of e or have these anchors with t<Q(n−3) and one of the following outcomes.

1. One polynomial table e′ preserves all e successes through b, with their original answers, and on every long B entry first scans the physical right sentinel after at most t+D+2DC completed updates. It emits only the corresponding e prefix before that scan. Thus even the *whole* answer fits on every such entry irrespective of maximum name. Short B entries can separately be patched.
2. One long B entry has C disjoint E166a retreat intervals before reaching its anchor, at least J starting at pairs (logical position, completed logical time) different from every anchor pair.
3. An actual e success through b with slack strictly below 2DC has an E166a retreat starting at an exact anchor pair with matching observation.
4. There are J distinct starting pairs of such retreats on e successes through b of slack strictly below 2DC, all pairs different from every anchor pair. The successes may repeat. Each retreat matches an anchor observation. In all retreat outcomes the launch precedes the original first right scan.

In 2 the intervals before the anchor are needed only if the anchor's desired wall visit has not yet happened. In 3 and 4 the successful computations are genuine old successes that lose the deadline on the respective probe tables. A counterexample would exclude every outcome at a common polynomial horizon under PB.

**Proof.** Use the following policy on e, taking no offer at the physical sentinel. Authorize on matches of anchor observations and both components modulo a common prime, always chosen to separate all unequal anchor pairs as well. Track logical time and input position modulo the prime from zero, updating only on logical actions with visible clipping. For each long B word directly test the claimed first-scan bound on this table. An e halt before its own first right scan produces the early-halt batch of R163a. Otherwise the real anchor scan must have all H left cells cached by last approach. If a physical visit has yet to occur, either the current outward plan already covers the target or this authorization sends the head there. Until visiting the wall there can be no retreat payment on that new outward leg, even on renewal. A larger unvisited goal cannot be canceled. Hence the visit occurs by the stated time, unless all C payments already occurred by the anchor. In that case each of the C triggering intervals ends no later than t. At most k−1 have an exact anchor pair, since logical times strictly increase through their starting points. This gives 2. The bound leaves room because Q(n)−Q(n−3)=6n+3 and D+2DC≤n. For short B entries apply [D94a](../D/cycle94.md) **outside** the final repair. Any incompatible e′ emission before seeing the wall is an e emission before its own wall, yielding a batch by [PI-134](../../proofs/passive120.md).

If the B checks pass, test for a lost e success through b by the k labelled SAT queries of PI-118, checking actual acceptance by e and failure by the proposed table. An empty result allows 1 with the ordinary guard. Any subsequently supplied lost success lifts to k failures of e. A decoded loss necessarily paid positive debt, and its original slack is strictly less than the sum of its debts. Take any one such payment. An exact anchor pair gives 3. Otherwise retain this pair. For each subsequent trial choose a prime separating all retained pairs from **all** anchor pairs. For each comparison exclude prime divisors of one nonzero coordinate difference. By [Z115b](../Z/cycle115.md) a prime polynomial in k+J+bitlength(b+2) suffices since times through Q(b) have logarithmic bit length in b+2. No retained pair can authorize a future payment. After J such losses obtain 4. This search changes only the observer, with no product over J trials.

Preprocessing includes the full measured runs, prime choices, labelled queries and decoding. The complete finite products including 36 rows per state, destination widths, shifted halts, marker and all recovery actions have size polynomial in the supplied data plus bitlength(b+2). A sufficiently large fixed polynomial b absorbs the logarithm even after downstream polynomial compilation. Bare PB supplies existence. Given an FP first selector the test yields a guarded version, with an actual lost success supplied later converting to a batch. No unguarded negative SAT conclusion or PV₁ implementation is claimed. The obstruction on actual successes can still arise on different continuations of the same prefix. The next test is to recoup the measured debt on those very successes.

**Comparison.** [D129a](../D/cycle129.md) reconstructs the whole prior input stream on demand. R163c uses a universal test over possibly impossible scans. E166b charges only retreats during actual executions. The parent fixed-clock note §6 changes the quantifiers on padding. [Ben-Amram, Christensen and Simonsen, Theorem 2.1, p. 6](https://cjtcs.cs.uchicago.edu/articles/2012/7/cj12-07.pdf#page=6) uses one-way input and marked origins. Neither provides the recovery here.

**Control.** Python 3 checks the payment bound on complete short motion strings, varying initial lead and wall. Expected E166 19764.

```python
from itertools import product
checks=0
for D in (1,2):
 H=4*D
 for steps in product((-1,0,1),repeat=H):
  for lead in range(D):
   for wall in range(lead+1,D+1):
    x,p=lead,0
    for i,d in enumerate(steps):
     if i<wall-lead: x+=1
     elif x<=p+1 and d==1: break
     else: x-=1
     p+=d
     assert 0<=x-p<=2*D
     if i+1>=wall-lead and p==x: break
    else:
     assert p<2*D-H and x-p<=2*D-H-p
    checks+=1
print("E166",checks)
```
