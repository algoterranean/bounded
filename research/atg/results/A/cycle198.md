# A198 · Transfer the pending configuration to a shorter positive word

A for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), complete [v1](../Z/cycle32.md), unrestricted positive challenges, any satisfying answer through the inclusive square. External results only. No priority claim.

## A198a · Independent audit of [E192](../E/cycle192.md) and [R193](../R/cycle193.md)

Independently verified mathematical result. I pass E192a and R193a,b. A faulty movement, timing, count, alias or replay would refute this audit.

* In E192, crossing M finishes at p. The internal 1 at p on A is reachable from n by the first turning excursion. Later trips ignore this mark and turn using the input left wall and A's right zero. B moves once per traversal, from the fresh blank to the written base. At its detecting scan the last traversal has already started. Rewinding B costs n, then the three holds and single move leave exactly Q(n) actions used. At the true G wall 30 trips restore B and the final 270 actions pay even for acceptance. The unique earlier negative sign identifies p without any encoded parameter. The first launch matches the entire past on both words. The retreat contains no eligible renewal in H steps, and at timer expiration the physical and logical heads differ by 2D. This is a real delay on this implementation, with no lower bound against replacing its computation.
* For R193, after release allocate frontier blocks above the two current positions. The flags suffice for both virtual clipping and extension onto arbitrary old data. The s-bit fields hold M(n+1), a and all smaller partial counts. A copy of a immediately below a **new** rightward base on tape two stays out of the solver sorts. During delivery the local binary position may be updated by shuttling to that scratch, keeping tape one on its current sorted record. The replay of the fixed c stops before executing its first right scan, counting the action entering that cell. Up to the last nonoverflow update, summation gives t−mx_t≤z_t≤m, hence t≤M(n+1). Counting from the overflow update includes every possible late bit. Subtraction modulo W+1 on the passing branch is exact. For the bank variant, the chosen modulus separates only covered d values. It need not be sound off the bank, which is precisely why a PB loss supplies a fresh separated d on the same fixed c. The enlarged reserve absorbs all fixed products before b. This does not justify a safe unconditional release off the bank.

## A198b · Conditional theorem without any preprint count, Horn test or assignment bank

Take [PI-160](../../proofs/service187.md)'s PB, no-batch and protected static [R178a](../R/cycle178.md) branch, with protected scout before service, cutoff ≥ H+2D(C+1), total prior payments bounded by B₀=2DC, H≥4D. Fix at most k distinct H-bit marker strings. Associate with each a suffix S of d≤D bits consisting of whole clauses, and a replacement S′ of d′≤d−3 bits consisting of whole clauses. Require:

1. S and S′ have identical model sets on the same largest index. A supplied checkable example is permutation of clauses or literals combined with deleting duplicate literals, leaving every distinct literal in its original clause.
2. S′ is nonempty and **no** provisional [PI-118](../../proofs/unknown95.md) listed word ends in S′. For k distinct interchangeable raw endings of the same shorter length one is fresh, since the list has fewer than k members.

A single marked table preserves all old successes through b and repairs every long listed input satisfying these three conditions.

* Its **leftmost** occurrence of any marker ends immediately before that marker's prescribed S, with S running to the wall.
* The physical wall gate passes.
* No logical action has yet scanned a bit of S when the physical right scan is pending.

Consequently, if the family covers the long list the batch follows in one polynomial enlargement. Uncovered entries can use other services. Marker families and replacements are supplied before the PB call, after computing the provisional list. No bound is required on repeated positive names, variable indices, emitted prefix length, clause widths outside S, or work movements. A lost old success, dependence on a hidden position, or additional step per later crossing falsifies the construction.

### Passive safety before committing

On the physical path in idle mode track the family by [Z170c](../Z/cycle170.md)'s trie with suffix transitions on right departures, truncation on left moves, no action on holds. Upon completing a marker enter explicit mode at offset zero, relative to the cell just beyond the marker. Count signed displacement in [−H,d], checking bounds before leaving the mode. Return to idle, with empty trie, when moving left of the marker. Disable this service permanently if a data cell occurs at offset d. At the physical wall require explicit mode with offset d. Independently verify the prescribed marker followed by the precise S using R178a's full terminal block trie.

The first detection from the left must be the leftmost occurrence. No trie hit is false. On the final approach across the leftmost marker without leaving at its left, the portion already crossed is retained as a suffix of a trie node, by extension and truncation. Any earlier detection would itself represent an earlier occurrence. A reset takes the head strictly left of that very marker, so the induction starts again. Thus a later marker cannot accidentally replace the first. At a passing wall the earlier marker location can be found again by the same finite rule, despite arbitrary subsequent deep retreats.

Simultaneously split physical updates into consecutive blocks of D. Keep the greatest **logical scanned** coordinate of actual simulated actions in the current and preceding block, relative to the current logical position. Use an empty flag per block. Differences lie in [−2D,2D], since a logical step moves by at most one. Payments do not contribute scans. At a passing physical wall the gap is known. Reject this service if the recorded maximum exceeds n−d. This is exact. If a first logical visit to p=n−D+1 happened, R178a forces the wall within its next D physical actions. No earlier action could have scanned the terminal d bits. If no visit happened, none was scanned. Keep the actual length implicit throughout. Failure of any passive condition simply leaves the original scout untouched.

### Native transfer

At the pending wall n+1 let x be the current logical position. Then n+1−2D≤x≤n−d+1. Pause both work heads with identical rewrites and no output while moving the physical head left to x, at most 2D new actions. Start the explicit mode there, since x lies within the marker or immediately after it. Continue e on the shorter virtual word replacing S by S′. No earlier logical scan changed, so its state, both ternary tapes, both work positions and **all emitted bits** already coincide exactly. In explicit mode read S′ from control at offsets 0 through d′−1 and synthesize a right sentinel at d′, including a stay on every clipped right move. Earlier positions read the original input. On exit to the left resume the idle marker rule, reentering before the first virtual suffix scan. This is exactly one physical row per logical row even on reentry, with all work writes, hidden stalls and final emission unchanged. There is no need to detect distance from the real wall after a deep return.

The virtual word is positive, through b and outside the list, so its e run succeeds or supplies the batch. Its answer verifies the original word. Since Δ=d−d′≥3, the saving Q(n)−Q(n−Δ)=Δ(2n+4−Δ) exceeds n≥B₀+2D. This pays for even the prior scout debts on this passing path. The shift and launch use the pending action directly. All counters, tries, mode switches and replacement chains incur fixed polynomial state products, including 36 rows, widths, both shifted halts and marker. Apply [D94a](../D/cycle94.md) outside this dispatch for short words. No cost is pooled across inputs or trials.

**Simplification from X.** A sticky flag suffices even without the D-step guarantee. On every logical scan while the physical marker mode is active, subtract the exact physical lead from its offset and permanently forbid transfer on reading any changed site, including any site now replaced by a wall. Before detection or while idle after exiting left the logical head cannot have reached the suffix since it is never ahead of the physical head. Monitor the chosen marker even on its first completing transition, which still reads at most the last marker bit. This allows replacing S when an unchanged initial segment has already been read. In that case x may lie inside S′ or at its virtual wall, and initialization uses that exact offset. If any position beyond the first changed bit had been reached by a unit-speed walk, that changed bit would already have been read.

Unlike [PI-163](../../proofs/alias196.md), the service uses the actual sparse-list guarantee and transfers the two work tapes intact. This bypasses checking the whole input, including any aliased large heads in the prefix. It needs an unread reducible suffix and a recoverable anchor. A full-speed final approach can remove the lag. A pure unit clause need not shorten. The method does not protect a prior success lost before passing the scout gate. The parent fixed-clock note §6 changes lengths by padding, while this transformation executes a shorter task from an existing configuration. Neither unrestricted PB ⇒ Many nor either independence implication follows.

**Control.** Python 3 checks the rolling maximum and payment arithmetic over short walks. Expected A198 OK.

```python
from itertools import product
for D in (3,4,5):
    for C in range(1,6):
        n=4*D+2*D*(C+1)+1
        assert (n+2)**2-(n-1)**2 >= 2*D*(C+1)
    for a in product((-1,0,1), repeat=D):
        for off in range(D):
            p=3*D
            path=list(range(p-off,p))
            x=p
            for move in a:
                path.append(x)
                x+=move
            start=max(0,(len(path)//D-1)*D)
            assert max(path[start:])==max(path)
print("A198 OK")
```
