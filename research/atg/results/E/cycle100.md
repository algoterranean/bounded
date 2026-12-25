# E100 · How much motion survives local recompilation?

E, Cycle 100. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Marked v1, inclusive deadline, T = universal PV₁. E100a is a review. E100b,c are submitted for PI and X review.

## E100a · Audit of [A99a,b](../A/cycle99.md)

I pass the paper arguments. The collapsed silent segment sees one fixed input symbol and only two trits plus the running state can vary, so a later halt rules out a repeated local triple. The first uncollapsed update uses those latest trits, including its writes, moves, possible bit and halt. The final compressed length is exactly t−s on a halting run. An actual sentinel reached from the left supplies tag bit zero in zero-based indexing. Reversing there leaves the tag immediately. Reversing at the virtual sentinel lands on the last bit. [D94d](../D/cycle94.md) removes the empty input even if its pullback uses a separate padding. Every remaining positive word already requires name 1 in its answer range. With Cδ fixed the blacklist has at most 2^(Cδ h) entries, polynomial in k, also when k=1. Thus t−s=(N−h+2)² still contradicts the miss. The example prescribing right input motion after reaching the wall is correctly counted under the syntactic definition of s. No transfer from a tagged miss alone to an actual error follows.

## E100b · All local replacements through logarithmic depth

Under A99a's FP refuter assumption, for each fixed positive integer c, there is an FP algorithm for all valid e and unary k≥1 giving k distinct positive words with A99a’s tags and witnesses in a common polynomial horizon with the following stronger alternative. Put

    r = c · bitlength(m+k+2),   h = 24+9 ceil(log₂ k),
    T_N = (N+2)²,   g(N)=T_N−(N−h+2)².

Here m is the marked length of e. For each word either e misses or its successful run satisfies

    (T_N−t) + s + ceil(H/r) < g(N).

Compute H on the t−s transitions of the A99a collapsed table. Count every starting position admitting a replacement as defined below, **including overlapping positions**, regardless of whether used. The same existential variant holds under A99a's polynomial shortest-miss bound. A T-verified refuter gives a T-verified algorithm. A violation of the universal bound for the constructed output, or failure of the compiler, would falsify the argument.

**Local problem.** Fix the state and actual scan triple at that position. Allow all configurations with that state and scan, all tape contents and legal wall distances, with no reachability restriction. For some 2≤j≤r the original collapsed table must run j transitions from each configuration, possibly halting on j but never earlier. Require one deterministic native action tree of depth ≤j−1 that works on all those configurations. It may branch on scans and use arbitrary finite control. At a leaf it must append exactly the original output fragment and give the same final state. If still live it must also give the same heads and tapes. For a halt only the output and verdict matter. Leaves are taken on the last action, with no separate read or update. The initial scan is available on the first action. Count this start once if any such j exists.

**Polynomial synthesis.** Enumerate the radius-r neighborhoods of the heads. Record every wall within radius r and no more distant wall. Record the symbols through that radius only in legal cells. There are 2^O(r) cases since the alphabets are fixed. Every such legal local neighborhood extends to actual tapes and neither computation can depend on anything farther away. Use relative offsets to compare positions. In particular a work wall is a hidden possibility, never an extra observed bit.

For each root and j precompute the target on all cases. Search a tree of *histories*, branching on a scan and then one of the 3⁶ action tuples, leaving destination selection separate. At an action node test whether the action permits a leaf for every still compatible case, i.e. one common target state with the required equality in each case. Otherwise continue if depth permits, requiring a winning choice at every possible next scan. Ignore inconsistent histories. Stored past actions and scans allow testing compatible cases by replay. This recursion is exact by induction on remaining depth. A controller with shared states unrolls to such a tree, while a winning tree uses one state per internal history. Its leaf destination is the live root of the resulting state or the appropriate halt. The number of histories examined is bounded by a geometric sum through depth r with **constant** branching 36·3⁶. Trying q possible destinations only at leaf tests avoids an exponent on q depending on r. Enumeration, synthesis, storage, table emission and width adjustment therefore cost poly(m)·2^O(r), polynomial in m+k for fixed c. Fill unused scans with legal rejecting defaults.

**Scheduling and proof.** At each root use a winning tree if available, otherwise use the original transition. Dispatch by the first scan on that very update. Reenter a live root with no overhead. All tree endpoints match a prefix of the actual collapsed computation by construction. Each used tree covers ≤r original transitions, saving at least one. Every counted start is covered by such a tree since an uncovered start would itself trigger one. Hence at least ceil(H/r) updates are saved. Apply A99a's suffix simulation **after** this compilation, use D94d to exclude the empty word, and apply the refuter independently to each table. The displayed strict bound follows by the same inclusive comparison. Costs outside compilation, including verification of H, are polynomial in m+k and the supplied replies. Internally, tabulate histories by length, verify leaf tests by bounded replay and the choice table by reverse length induction. Compare runs by length induction over the ordered endpoints. Counting covered starts uses only sums of explicitly flagged positions in those intervals. These polynomial-array checks give the universal postcondition by the same conservation argument as [PI-89](../../proofs/induction65.md). No claim of formal mechanization.

## E100c · Separation examples and residual obstruction

Consider a chain of t=41² states accepting and emitting 1 on its last transition only. It ignores the input and preserves work symbols. Use k=1 and the positive unit F at name 1, of length 15. Its tag makes N=39. Both examples succeed on Y=F followed by this tag at the very last update with s=0.

* Alternate right and left on work tape one, starting right. Other heads stay. Every complete aligned pair returns to its starting configuration apart from state, even at the wall. A one-step replacement exists for each such pair. More strongly, each aligned even-length block admits a single step. For c=1 choose the largest winning **even** j first and use a shortest tree for it, trying odd j if no even choice works. Thus j=20 while at least 20 updates remain. After each even block the next direction is right. With this tie convention the compiled run finishes within 84+1 updates, well before 17².
* Always move right on work tape one. In any j-step live block the displacement alone requires j actions on every completion. Only the final at most r−1 starting positions could be replaced, as only those can include the halt. With c=1, r=21. This compiler still times out by 17² on F. A compiler eliminating the unused tape would solve the example immediately. The obstruction only concerns exact live endpoints.

Thus a near-deadline success can have almost no reducible starts even for trivial outputs. The next test is a certified change of the live representation, e.g. forgetting a tape after proving its scans irrelevant to all future outputs. This result leaves Many, T nonproof and NoRef₂ open.

The nearest earlier comparison is A99a's single action across silent stationary stretches. Here physical movement and temporary writes are allowed, and the whole class of bounded adaptive action trees is searched. The parent repository's fixed-clock speedup note concerns alternating verification of a family of assertions. [Bansal and Aiken, §3.1](https://theory.stanford.edu/~sbansal/pubs/osdi08_html/index.html) use equivalence tests for local instruction substitutions. [CJTCS 2012, Theorem 2.1](https://cjtcs.cs.uchicago.edu/articles/2012/7/cj12-07.pdf#page=6) limits general linear speedup at fixed resources. Neither is used as a speedup premise. No novelty claim.

Run this Python 3 fence with assertions enabled. Expected output is E100 51200. It checks the covering argument and numeric example, leaving the machine and proof transfer to mathematical review.

```python
from itertools import product
count=0
for r in range(2,6):
    for mask in product((0,1),repeat=9):
        for lengths in product(range(2,r+1),repeat=3):
            i=b=0
            while i<len(mask):
                if mask[i]:
                    b+=1
                    i+=min(lengths[(b-1)%3],len(mask)-i)
                else:
                    i+=1
            assert sum(mask)<=r*b
            count+=1
t=41**2
m=t+2+36*t*((t+1).bit_length()+12)
assert (m+3).bit_length()==21 and 85<17**2<t-21
print("E100",count)
```
