# E132 · A moving input on writable returns

Cycle 132, E for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), any satisfying answer allowed, inclusive Q(N)=(N+2)². No separation hypothesis. Proposed mathematical proofs. Compare [PI-141](../../proofs/restore130.md), [A129a,b](../A/cycle129.md) and [E128a](cycle128.md). No novelty or unrestricted implication claimed.

## E132a · A measured extension beyond logarithmic confinement

Take PI-141's powers, epochs, phase partition, advance, exit and final conditions on each positive success. In return allow the first work head to wander up to L from the switch position with arbitrary writes, and let the input move **independently over its whole length**. Keep the restrictions on the first head's interval and resynchronization on entering final. The return need not halt near its entry on tape two.

Measure on the **original** return, including its final scan. Write v for the starting second coordinate and v+D for its last scanned coordinate. Use the following two statistics.

* J counts recenters after initialization. At return entry center a window on the input head. At later L-step epoch starts recenter on the input head if its displacement from center is at least L. Thus LJ is bounded by total input travel in return. Rapid motion wholly within a small neighborhood can cost zero recenters.
* For D>0 consider the D edges from v to v+D. Let U count those crossed exactly once up to the last scan **and** for which some later return scan is at input distance greater than L from the input coordinate on first arrival across the edge. Use U=0 for D≤0. U is always at most max(0,D). Neither statistic has to be supplied at compilation.

For all such tables and unary k there is one polynomial recompiler preserving every claimed success's verdict and output within

    .9991 t + y + 1000(N+L+2) + 20LJ + .016U

updates. Here t counts all original updates, y all emitted bits. A longer compiled run, an uncharged input access, a missed shortcut needed for the bound or a nonpolynomial marked table refutes the claim.

**Access to the moving input.** Retain PI-141's original physical input after preload. Reserve a zero-position flag in the leading trit of first physical slot zero, preserving that trit when shifting windows during advance. All nonzero slots have a blank leading trit initially. When changing to return, set a temporary mark at current physical slot a if nonzero. Send the actual input to its left sentinel and rewind the first physical cursor to its zero mark without updating the stored cut. Return to a, moving the input exactly L steps for each d physical steps, then by the cached offset of the logical head in its block. If a=0 omit both work walks. Detect arrival on scanning the marked slot start and preserve the mark for the subsequent parking operation (use the zero flag itself when a=0). This takes at most 8(N+L+2) updates. The first tape is untouched apart from flags. Park it as in PI-141. Its frozen local cache suffices for all first-work movement in return.

Maintain radius 3L input data, clipped to visible walls, with the physical input parked at the window center. Initialization visits these positions then returns. On recentering, move by the known relative displacement less than or equal to 2L, then load the new clipped window by a round trip to each end. Allow 20L updates per recenter, all other services frozen. At epoch start the head is less than L from center. Therefore all L logical input scans and even an L-neighborhood of each such position are present in the array. Emissions, arbitrary adaptive logical moves and simultaneous work exchanges now use exactly PI-141's regular charged epochs. For entering final ignore the obsolete input offset and walk to the physical right sentinel before the final positioning sweep. Restore the borrowed storage and the paired first cache as in PI-141. All input scans outside epochs are covered above or in the additive term.

**The ray calculation.** For a rightward exit, call a singly crossed edge good when not counted by U. At each good arrival the remaining return stays on the fresh right ray and within the recorded radius-L input neighborhood of that arrival. Its remaining duration to exit is determined by the current state, the full local first-work data and offset, and this input neighborhood with wall flags. Let K be the number of these descriptions. K is polynomial. Two equal descriptions give identical futures by induction with translated second addresses, since no earlier second cell is consulted and output is unreadable. Thus there are at most K good arrivals.

In the first 1000K return steps keep relative position and rightmost displacement from v as in PI-141. At a new strictly positive maximum use a table testing for an exit within another 1000K steps without crossing left of this arrival or leaving the stored input or first-work bounds. Use the L-radius measured from the tested input position, even if a larger window is available. The exit action itself can leave these bounds. The table contains exact updates to the visible data, destination and output template indexed by the initial description and read in order at one bit per update. The resulting final input position need not be encoded globally because resynchronization is promised and the real input is free for final positioning. If the test succeeds, end physical simulation of return at this arrival. Trigger only at an actual live return scan. As in PI-141 the testing occurs during unrolling, charging the incomplete epoch and all emissions.

Let D′ be the displacement to that stopping cell or the original last scan in the absence of a shortcut. The single crossings through a positive stopping cell are single crossings on the original run too, since no omitted step recrosses them. When the return duration R is at most 1000K, any earlier good single crossing would itself have triggered the test. Hence at most U+1 single crossings remain. Otherwise K≤.001R, so the bound is U+.001R. Three traversals are needed for every other edge, giving

    3D′ ≤ 1.002R + 2U + 2    when D′>0.

In particular the upper bound does not require recognizing single crossings online. For D′≤0 restoration remains governed by min(A,R) with advance duration A.

**Accounting.** Use PI-141's w=7(L−d)+20 and d=.99L. The right rewind uses at most (w+2)(D′/(3L)+2)≤.008R+.016U+5L. The left rewind is at most .0088(A+R)+5L. Together with the epoch rate ≤.99003 the claimed .9991 coefficient suffices. New pre- and post-return alignment, first input window load and the original switch and parking allowances fit 1000(N+L+2). The table includes O(L) extra bits, polynomial local indices and counters, and polynomial-length templates for each tested row, with 36 complete rows, revised destinations, both halts and marked widths. No time is charged to the shortened virtual input beyond its actual synchronous simulation.

**Exact-clock consequence.** A sufficient class condition is 20LJ+.016U≤.0005t+C(N+L+2) on every transferred positive success, C any fixed constant. Then with h=24+9 ceil(log₂(2k)), a sufficiently large fixed multiple of L+h+2 as a raw length cutoff lets the .0004 quadratic margin cover 2h(n+2)+h² and all lower order terms at N=n+h. PI-141's order of compilation, virtual suffix and short exclusion applies. PB gives existence, an FP selector gives generation and a verified selector needs verified trace premises, finite ray and recenter comparisons by length induction and [PI-89](../../proofs/induction65.md) conservation. In particular no bound on first-miss degree or eligible visits is used. One example is any fixed number of full input sweeps while the second head is to the left of v, followed by arbitrary local shuttling confined to one interval of length L−1 whenever the second head stays strictly right of v until exit. Here LJ=O(N+L) and U=0. A different example permits D=O(N) and unrestricted locations of the input sweeps.

## E132b · Even two input passes defeat the old fresh-ray test

For arbitrarily large N divisible by 15, take N/15 positive units on variable one. Use a table with O(N) states. Advance for just the initial update, moving input, first work and second work heads right once. Write only blanks. In return keep work one parked at one. For each of N data cells spend N updates counting down in control and move right on the last of them. At the right sentinel move left, return left across all N positions to the left sentinel, then move right to position one. During all these N²+N+2 updates advance work two writing blanks. Take an additional return exit staying on both visible positions and entering final. In final wait exactly 3N updates including accepting with the single output bit one. Indeed

    1 + (N²+N+2) + 1 + (3N) = Q(N).

All rows can be filled legally with the stated counters, preserving synchronization on the two phase changes, with no hidden movement or input advice. For fixed k and logarithmic L and large N the advancing dictionaries need only their usual PI-141 entries. Every right edge before the exit is crossed just once. During each forward countdown there is still a future visit to **both** input endpoints, so all N² arrivals during those countdowns count toward U when N+1>2L. This gives D≥N² despite only O(N) input travel and q=O(N). Thus a universal bound 3D≤R+O(q+N) fails, even on actual final-step successes with the first tape stationary. A violation of the count or nonpositive formula would refute this example.

This example merely delays a trivial answer. It does not force intrinsic time. The next target is to bypass storing fresh segments by exploiting repeated input-conditioned countdowns without sacrificing early returns on other inputs. No unrestricted PB implication follows here.

**Reproduction.** Python 3 checks sample rewind arithmetic and countdown clocks only.

```python
tests=0
for R in range(1,300):
    for U in range(R+1):
        d=(1002*R+2000*U+2000)//3000
        for L in (100000, 234500):
            w=7*(L//100)+20
            assert (w+2)*(d+6*L)*1000 <= 3*L*(8*R+16*U+5000*L)
            tests+=1
for N in range(15,15000,15):
    assert 1+(N*N+N+2)+1+3*N==(N+2)**2
print("E132",tests)
```

Expected E132 90298.
