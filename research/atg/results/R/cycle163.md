# R163 · A short physical probe before a late sentinel

Cycle 163, R for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), exact inclusive Q(n)=(n+2)². Proposed mathematical results. No separation assumption or priority claim.

## R163a · A deadline for every prefix

Fix valid e, unary k≥1, any positive F with witness a and length n. For any token boundary j≤n let u(j) count updates completed before the **first live scan** of input cell j+1. Cell zero is the left wall. Write infinity for no such scan on the unclocked run. Let h=24+9 ceil(log₂ k), D=21+h. Either obtain k distinct actual witnessed e failures at lengths polynomial in n+k, or simultaneously

    u(j)<Q(j+18+h) for all such j.

In particular for n≥D, at j=n−D there is time to read D bits and then begin even a full answer at the sentinel. Indeed u(j)≤Q(n−3)−1 and D+max(1,v)≤2n for largest name v. This is a bound on elapsed time by the *first* scan of j+1. It offers no position oracle to the program.

Complete the first j bits to a positive A. At a clause boundary do nothing. With an open clause, finish any partial literal, adding one stroke if still necessary and a terminator. Append a literal on name one true under a and close. At most 6+9+3 bits are needed. Earlier complete clauses still hold under a, truncated to A's maximum. This maximum cannot increase above v. Append to A the k distinct [A99a](../A/cycle99.md) tautologies, extending a by a free bit if A and F are empty. Each word has length ≤j+18+h. If u(j) violates the bound, all these runs share their starts until halt or their own deadlines. Without an early halt all time out. If e halts before reading j+1, even on the update moving onto that cell, append to F a tautology on v+1 or v+2 chosen to give final maximum different from that halt's output length, then the k tags. A halt beyond the original deadline still works because any earlier cutoff is itself a failure. No acceptance with a different verifying answer is possible.

One may replace k by r+1 where r is the number of recorded misses in the tested completion cylinder through the relevant horizon if every unrecorded miss activates [PI-118](../../proofs/unknown95.md). The early-halt alternative still uses k. For d pairwise prefix-incomparable cuts use L distinct tags at each. If dL≥k then fewer than ceil(k/L) of these cuts can violate their corresponding L-tag bounds without a batch, by disjointness.

## R163b · A constant distance for a minimal timing error

A timing error is a positive word with no live first right scan by Q or with t+max(1,v−|p|)>Q for prior updates t and emitted string p there. It is an actual miss, except that the no-scan condition alone permits a lucky early acceptance. In that case use the early-halt batch above. Start with any actual timing miss of e. Either obtain a batch or an actual timing miss of no larger maximum such that, for its length n≥21,

    u(n−21) < Q(n−3).

For n<21 use the initial left scan instead, with n+1≤21 steps to the right wall. To prove the result, remove the tags from R163a. If the test fails, A has length ≤n−3. It cannot inspect j+1 through its own deadline. Unless an early halt supplies a batch, A times out before its first live right scan. Descend to A. The chain of distinct witnessed misses either attains k or terminates. In a guarded list B every descended error belongs to B or gives the batch. In particular a shortest timing miss satisfies the bound. This does not force the constant radius on *every* timing miss. If an earlier probe solves the shorter error, applying the argument to the next one requires fresh justification.

## R163c · A real-time test that moves the physical frontier

For any D≥1 at most a fixed multiple of the bitlength of the unary data plus marked length, set H=4D. There is one polynomial compiler serving every logical action of e on its own update, preserving every success. It may instead take a sound [R120a](cycle120.md) offer on the **physical** first right scan. On a logical scan at position p call the following test good.

* The H input cells just to its left are cached, or the cache extends all the way to the left sentinel if closer.
* From this state and the actual three current scans, every continuation still live after H updates has net logical input displacement at least 2D−H. For this sufficient test enumerate all future scan triples independently, even inconsistent ones. Compute displacement from moves corrected for visible stalls.

The second test is an offline finite tree with at most 36^H branches. In particular it succeeds if every surviving path uses enough stays and right moves to avoid an almost uninterrupted retreat. One can take H any fixed multiple of D at least 2D with corresponding cache. Both work heads, writes, hidden origins and clipping are unrestricted.

Until taking an offer, for every good scan with f completed actions the physical head will have visited p+D (or the right wall if nearer) by time f+D, provided the run continues that long. A visit after f+D completed moves gives a scan on update f+D+1. For this assertion a wall already visited counts. Cache the last H positions to the left of the logical head by ordinary relative updates, allowing unknown entries. At a first-ever visit to position p all the required entries are known. The final approach from each of them stayed in the radius.

**Physical walk.** Keep the physical input x at or to the right of p. When together, follow e unless starting a test. On authorization aim for p+D, stepping right every update until reaching the target or wall, then return one cell per step until meeting the virtual head. Stop at equality only on return, not during the outward leg. If the gap is one and the virtual step is right, stay instead of crossing. On equality resume literal motion with the next scan. While apart keep all intervening data, including the logical cell. On a virtual left step use the left cache. The true work scans and actions, any output and halt are always served on the current update.

Allow renewed authorization on **each** good scan before the first physical wall. If x≥p+D the desired position has already been visited. During an existing outward leg ignore a target no farther than the present target. In every other case with x<p+D replace the plan by the new outward and return plan. Thus an outstanding unvisited target is never lost and is approached without pausing. At the physical right wall test the offer before taking any logical row. On abstention disable all renewals. If together resume literally, otherwise turn back now.

To check storage, from the last authorization at p₀ the current plan starts at x∈[p₀,p₀+D]. It takes at most D moves outward, then at most D to return to p₀ on a hypothetical uninterrupted return. At H steps its hypothetical position would be ≤p₀+2D−H, unless clipped on the left. By the test the live logical head would then be at least there. The two heads must therefore have met on return, with the crossing adjustment or at the left wall. This argument only uses left cells cached at that authorization and scans since then. A renewal resets the proof with its own cache. The gap is ≤2D during the outward leg and cannot grow on return. At any live step needing an earlier logical cell, that cell is at most H positions left of the latest launch and was either cached or crossed physically. Preserve the left cache separately from the moving gap, inserting departures and shifting unknowns. Work never waits. No hidden wall is tested.

Use R120a on the physical walk with the real emission trie. Its complete token crossings and sparse masks remain valid for arbitrary reversals. An offer completes the already emitted prefix to a verified answer. On any old success at least max(1,v−emitted) updates were still needed. Start the suffix on the physical wall scan and accept on its last bit, or accept on that scan if empty. Hence an earlier wall cannot cost a success.

**Application.** Use D from R163a. On any listed F of length n≥D reaching the good scan at j=n−D, a covered R120a witness suffices. If a pre-wall logical halt prevents service or a printed bit conflicts with the chosen witness, use R163a or [PI-134](../../proofs/passive120.md) on e. Before the physical first wall there is no earlier logical right scan. Otherwise that physical scan occurs after ≤u(j)+D completed moves, with compatible output, and R163a gives enough time. The same proof uses D=21 for R163b, with the short case needing an authorized left launch or separate [PI-127](../../proofs/merge112.md) repair. Short entries for the general result can also be patched by PI-127 on the resulting table. An incompatible pre-sentinel emission on a success-preserving wrapper likewise converts by PI-134. A false bound, lost authorized visit, unknown symbol needed in the gap or delayed old success would refute these claims.

**Cost and scope.** The cache, gap, target and scan trees use 2^O(H) possibilities multiplying polynomial control including the R120a budgets. Charge all 36 rows, exact widths, shifted halts, marker and output chains. Set these caps before PB. All preparation, trigger checks on given traces, completion tests and k descent steps cost polynomial time in the supplied data. PB gives existence, an FP selector enables guarded generation and [PI-89](../../proofs/induction65.md) supplies the usual conservation after bounded induction on the completion arrays, scans and relative cache updates in the verified version. These are paper arguments. Compare [D129a](../D/cycle129.md), which needs a continuing input reconstructor, and [PI-151](../../proofs/escrow156.md), which funds restoration with actual earlier savings. Here only a short local future is used and the virtual work does not stop. The parent fixed-clock note §6 changes padding quantifiers and supplies no such guarantee. A permitted long left retreat still blocks this particular probe, even when inconsistent with real work contents. Next test the left drift using only reachable work histories. This leaves unrestricted PB ⇒ Many and both independence goals unresolved.

**Control.** Python 3 checks the free-return arithmetic without renewals. A fresh authorized plan uses this bound again. Expected R163 12884.

```python
from itertools import product
checks=0
for D in (1,2):
    H=4*D
    for steps in product((-1,0,1), repeat=H):
        if sum(steps)<2*D-H: continue
        for lead in range(D):
            x,p=lead,0
            for t,step in enumerate(steps):
                p+=step
                if t<D-lead:
                    x+=1
                    assert x>=p
                    continue
                if x<=p+1: break
                x-=1
                assert 0<x-p<=2*D
            else: assert False
            checks+=1
print("R163",checks)
```
