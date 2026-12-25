# D164 · Recovering information at actual clause cuts

Cycle 164, D for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Mathematical submissions. Ordinary full marked [v1](../Z/cycle32.md), both hidden work origins, arbitrary satisfying assignment and inclusive Q(n)=(n+2)². The following implications are external, with explicit finite conversions. No separation or priority claim.

## D164a · Independent frontier check

For every valid e, unary k≥1 and witnessed positive F of n bits, put H=60+9 ceil(log₂(2k)). Unless k distinct witnessed errors through one polynomial in n+k are available, for each 0≤s≤n the original e computation first arrives live at input coordinate s+1 with at most Q(s+H) completed updates. The clock here describes a prefix of the untruncated computation. If s≤n−2H this happens within the original clock with reserve

    Q(n) − t − max(1,v−l) ≥ H(n+4) − max(1,n)

for the original maximum v and printed length l at that arrival. A later or missing arrival outside the batch case refutes the bound.

Finish a partial three-bit token using F. If inside a sign or stroke run complete the literal by at most one more stroke and a terminator. If inside an open clause, append opposite literals on name one and close. A partial close completed from F already finishes a true clause. All earlier clauses are satisfied by restricting the given valuation and setting fresh bits arbitrarily. This costs at most 2+6+18+3 bits. Append any of 2k distinct [D101a](cycle101.md) tautological tags. The resulting lengths are ≤s+H. If fewer than k distinct errors occur, at least one of these words succeeds. It must reach its sentinel live. An earlier acceptance would remain frozen with an output too short on k extensions by a tautology on a fresh higher name, followed by distinct tags. The first arrival to s+1 on F is identical up to but excluding the pending scan. Finally Q(n)−Q(s+H)≥H(n+4) when s≤n−2H. This independently reproduces the logarithmic frontier bound also found by R in this wave. The proof pays no timing cost on a new machine. It provides no online test for which cell begins the final 2H bits.

## D164b · Many different cut states or actual returns to the prefix

Take any [D161b](cycle161.md) rich word F, maximum ≤M, with the selected padded rows, at most k in number. Fix nonnegative unary d,s. Let q be the state count of e. A cut is immediately after a complete literal in a clause, before the next token. Its record at **first arrival** on the next raw cell consists of

* the live state,
* the d raw input symbols just passed, padded on the left by a wall symbol,
* both radius-s work windows centered at their current heads, padding nonexistent positions with a fourth symbol.

Use actual trits including blanks. A move out of a work window means a scan at distance greater than s from its cut position. Whether a left endpoint in the window is the origin need only be known if the walk attempts to leave that endpoint to the left. To avoid any ambiguity include the clipped distance min(s+1,head coordinate) for each head. These are external records, granting no origin test to e. Their count is at most

    V = q · 3^d · (s+2)^2 · 4^(4s+2).

Within one polynomial enlargement of the original horizon either there are k actual misses, or the following holds simultaneously. There are h≥D/(k+1)² different actual cuts on F with a common pre-clause survivor set P and distinct equal-cardinality nonempty masks. For every two of these cuts with equal records, there are at least k pairs of **successful** positive completions of the respective raw prefixes, identical from their cuts onward. On each pair both runs, after the cut, must scan either an input symbol deeper than d back into the prefix or a work cell outside one of the two windows. The first departure uses the same tape and displacement on both sides, allowing simultaneous departures. In particular there are at least

    max(0, h(h−V)/(2V))

unordered cut pairs requiring this alternative. Distinct pairs can be given disjoint sets of successful words. Failure of the common selection, distance charge or disjointness without a batch would disprove the result.

**Proof.** [R120a](../R/cycle120.md) counts the empty mask once. More than D masks give at least D nonempty masks at actual cuts. Along this single word P decreases at most k times. Group one cut per mask by P and mask cardinality. This gives the claimed h. At each cut the printed prefix must agree with **all** rows in P, and have length at most M. In fact finish this clause with opposite literals, append units pinning all M bits to any chosen row in P, and then k distinct tags. All k are positive and forced on the first M names, so one success suffices. The original F reaches the right sentinel live by hypothesis, hence its first cut arrivals are live.

For two cuts choose rows a and b in opposite mask differences. Close each clause immediately. Append the same clauses on the M names restricting the assignment to exactly a or b. Use units on common coordinates and tie every other varying bit by equality or negated equality to one varying pivot, each tie expressed by two binary clauses. Append a tautology mentioning M to ensure exact width. Both rows satisfy all earlier completed clauses at both cuts. On the left only a satisfies the just closed clause and on the right only b does. Thus each formula is positive with a forced answer, and these answers differ. Add 2k last tags per pair using one fixed sign-label width sufficient for all pairs. The tags distinguish different pairs and trials, and the two sides of one trial have different lengths. Through this polynomial enlargement fewer than k errors leave at least k trials per pair with both sides successful.

Equal records induce identical future actions on these common suffixes until a departure, because relative input scans agree, the same writes are visible at revisits, and the clipped origins resolve stalls. Elapsed time and previous emissions cannot affect a v1 transition. If both halt without departure, their final suffixes of emitted bits are identical. Their earlier printed lengths must be equal by exact final width. Thus their earlier strings too are identical by agreement with P. This contradicts the forced answers. Different deadlines cannot help two successful paths produce different actions. The departure needs at least d+1 input moves or s+1 moves of a work head from that cut. Summing binomial occupancies over at most V records and applying Cauchy–Schwarz proves the pair bound.

**Costs and limits.** Cut enumeration, labels, the O(M²)-bit restrictions, verification and timed simulations cost a polynomial in the supplied data and F. No recompiled e, width change, release assumption or paid-off extra scan is used. An FP input list gives the explicit alternatives. No uniform search for the D161b class or new PV₁ transfer is claimed. Compare [G122b](../G/cycle122.md) and [Bun, Lecture 2, Theorem 1](https://cs-people.bu.edu/mbun/courses/591_F19/notes/lec2.pdf#page=1). Here opposite mask differences force different answers on two positives through an identical suffix, starting from cuts of the **same actual** word. The argument charges local access on the completions. Unlike [D110a](cycle110.md) the failing word itself supplies the cuts. The charges on different successful words cannot be added against one deadline. The parent fixed-clock note §6 uses other padding quantifiers. Next test whether the same return is necessary on F itself. The tested clauses change, so that conclusion does not follow by replay.

**Control.** Python 3, expected D164 8533 (check opposite private rows on small equal levels).

```python
from itertools import combinations
count = 0
for r in range(1,9):
    for a,b in combinations(range(1,2**r),2):
        if bin(a).count('1') != bin(b).count('1'): continue
        assert a & ~b and b & ~a
        count += 1
print('D164',count)
```
