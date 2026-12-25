# G124 · Many individual continuations require information from a distance

G, Cycle 124. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), Q(n)=(n+2)² inclusive, any satisfying answer. Paper proofs. No separation assumption.

## G124a · Audit of R123

I pass [R123a–c](../R/cycle123.md). Every continuation touching a cell farther out scans the intervening cells. The initial trits in the four one-sided ranges therefore suffice even if the selected execution later overwrites all of them. A work position clipped to d suffices since observing any effect of a left stall from position d requires scanning at least d+1 cells. No output length field is needed. With unequal preprint lengths a copied suffix has the wrong total length, and otherwise the same required prefix is present at the two cuts. The crossed maximum is fixed by the header and guard. Distinct ordered pairs omit different key intervals. The suffix bound counts at most four realizing continuations for the four half-ranges. In R123c a block has at least half successes and r≥4 with its parameters. A failed interval reconstruction or two different pairs losing the same keys would falsify this audit.

## G124b · Individual response changes on actual cuts

Use R123b with a successful set I in one block, s=|I|≥2 and N=2^s. Consider the N cuts indexed by subsets of I in that order. Assume fewer than K genuine missed formula words among the explicit crossed words. Let d≥0 and integer 1≤h≤s. Put

    V=q(d+2)² 3^(4d+2).

Outside at most K−1+V(1+2^(s−h)) exceptional cuts T, there are at least |T|−h+1 different successful selectors i at T for which the following holds.

* Some earlier cut S with i in T outside S has the same control, work positions clipped at d+1, and both relative work windows [−d,d] at first arrival, padding negative positions with blanks. On continuing with the suffix from T and selector i, the actual S and T configurations **cannot give the same future actions through the accepting halt**. The earlier configuration on that crossed input gives a correct answer by its own deadline.

* Along the actual T success, either the input recedes beyond the common guard of L bits or the computation must use an observation affected by initial work information outside the windows, including a possible distant wall. In particular a common simulation treating all outside work as arbitrary cannot certify the actual continuation from these windows and the guarded input alone.

**Proof.** Group cuts by these records. For a given T take the intersection of all earlier subsets in its group, using I for the empty intersection. This intersection decreases by inclusion. At its last size ≥h, all earlier group members must contain h fixed indices. Hence at most 1+2^(s−h) cuts per group have intersection size ≥h. Remove them and every T with any crossed miss aimed at T. At most K−1 such T exist by the omitted keys.

For each remaining T and i in T outside its intersection choose a preceding S lacking i in this group. If the T actions could be copied through acceptance on that crossed word then the R123b output argument gives a missed crossed word. Since the crossed run succeeds, even its emitted suffix together with the verdict cannot agree. Compare the two actual traces until the first discrepancy. As long as relative movements agree, writes already made to the same positions can be reused freely. The scanned input agrees in the shared suffix and guard. Initial work differences are possible only beyond the windows. A discrepancy in left clipping of a prescribed work action also requires travel beyond d, because the origins are either exactly aligned or initially farther than d. Therefore at least one observation in the comparison is affected by information beyond the declared region. There need be no charge for traversing fresh blanks whose variations have no effect. A violating selector count with fewer crossed errors and no such differing continuation would refute this argument.

For instance let h=ceil(s/8), q≤2^(s/64), d=floor(s/128) and K≤2^(s/2). The exceptional fraction tends to zero. All but a vanishing fraction of subsets also have size at least s/3 by the variance s/4 of the uniform subset size. Thus a positive fraction of the selectors at almost every cut exhibit the alternative. Some actual successful trajectory does so at a positive fraction of all cuts by averaging. This does **not** sum the travelled distances. A single later excursion could serve many cuts. The table, K and s may vary. All comparisons are computable by explicit polynomial scans in the expanded family and marked program length, including the crossing witnesses. Increasing R123c's constant in the logarithmic choice of the block width makes these parameters available with a polynomial test.

## G124c · Interactive communication and the cost of the requests

Let Alice have the prefix through S, Bob the suffix index T, with the table, block and selector list public. Allow an arbitrary deterministic binary protocol, terminating on every S,T, with Bob returning one bit for each i in I. Require Bob to tell whether the run from Alice's actual first-arrival configuration on that suffix ultimately accepts with precisely the **future** output of the successful T continuation on i. It suffices to simulate as many additional updates as that T continuation took, using equality of timed action lists including halt instead of ultimate output equality. Alternatively use a cap at the larger of the two full formula deadlines for all these words, counted anew from arrival, and compare the future output and verdict up to that cap. Earlier preprints are excluded in either test. This is a communication test, not extra time for the underlying success.

Every diagonal T,T gives all ones. At most K−1 diagonal indices T can have any earlier S yielding all ones, since that would give a missed crossed word using i in T outside S. Thus at least N−K+1 different transcripts occur on diagonals. In detail, if S,S and T,T share a transcript, S earlier, then S,T follows it by induction on the two speakers' messages. Bob has the same local input as at T,T. Pair each repeated diagonal with its earliest occurrence. This forces one error per repetition. The proof allows arbitrary preprocessing, nonlinear recoding and reuse between the selector queries. Compare the rectangle argument in [Bun, Lecture 2](https://cs-people.bu.edu/mbun/courses/591_F19/notes/lec2.pdf#page=1).

Consequently at least N−K+1−2^b diagonals cost more than b bits by the prefix-free leaf count. If requests are free this implication fails. Bob sends T, Alice computes the whole test with no local cost constraint and returns the single AND of the answers if only joint agreement is sought. For the full vector she may first send a one-bit diagonal flag and return nothing further on diagonals. A small number of incoming bits on a successful run is therefore consistent with the transcript lower bound. The information test supports no unrestricted quadratic lower bound. Next seek disjoint time intervals requiring independent distant information, beyond these overlapping suffixes.

**Reproduction.** Python 3 checks the predecessor-intersection estimate on partitions of the ordered sets only.

```python
checks=0
for s in range(2,10):
    seq=sorted(range(1<<s),key=int.bit_count)
    for m in range(1,26):
        for h in range(1,s+1):
            old=[(1<<s)-1]*m
            bad=[0]*m
            for t in seq:
                g=t%m
                bad[g]+=old[g].bit_count()>=h
                old[g]&=t
            assert max(bad)<=1+(1<<(s-h))
            checks+=1
print("G124",checks)
```

Expected G124 1100. These finite checks do not prove the native claims.
