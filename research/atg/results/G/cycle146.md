# G146 · Choose validation orders on the supplied words

Cycle 146. G for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Native marked [v1](../Z/cycle32.md), Q(n)=(n+2)² inclusive, any satisfying output, T universal PV₁. Paper arguments, no hardness or priority premise.

## G146a · Audit of [D143d](../D/cycle143.md)

I pass the claimed replacement on the stated hypotheses. A lost listed offer, false report or count exceeding the quoted polynomial would refute my audit. Every reached clause mask for a set S of literals has entry i exactly when S⊆A_i. Duplicate literal events have no effect. A proper partial exit resets the local state. At each complete active close the mask can therefore be unioned into the persistent global marks from [Z141b](../Z/cycle141.md). Keeping the global alphabet check matters, since a false literal absent from A_i may occur off-list. Every nonempty mask admits some i witnessing that S lies in the downset of A_i. The empty mask costs at most one extra state, even though a missing local lookup off-list may also safely disable reporting. Enumerating all distinct intersections and their successors is output sensitive. For the chain count take the smallest column in each chain among the selected columns in that chain, leaving an empty choice when none was selected. The strict example keeps all old positive literal prefixes, and the new mixed names contribute exactly the common negative literals. No coverage on an unbounded-K class follows.

## G146b · A polynomial test for ordered common literals

Use r supplied positive words F_i and their witnesses a_i of lengths v_i≤M as in Z141b. Zero extend rows to M for evaluating literals. Group all clauses by their **first signed literal** h. A variant can use one class for everything. For each h independently, permit a separate order π_h of the r rows. In the row-i clauses of class h require some literal in each clause true simultaneously in a_i and every earlier row in that order. Different clauses can use different literals. Quantifiers are one order per class, then every listed clause, then one shared literal.

There is an exact polynomial algorithm for finding such orders if they exist. On success a single table of size polynomial in q+r+M+2 preserves all successes of a q-state e and solves all listed words satisfying Z141b's timing and compatibility conditions at first right scan. Neither number of clauses, their widths, number of mixed signs nor K enters the state bound. Construction time charges all supplied words. The negation would be a missed feasible order, ungrounded offer, lost success or budget violation.

**Order search.** Start with every row remaining. A row i can be placed last if every class-h clause in F_i contains a literal true throughout the remaining rows. Test by explicit scans. Place any such i last, remove it and repeat. Necessity follows by looking at the last row of a feasible order, and every restriction of a feasible order remains feasible. Thus arbitrary successful choices work. On failure there is a nonempty surviving subset in which each row has a listed clause with no common true literal on that subset. This subset alone certifies infeasibility for this class. Rows without constraints can always be removed.

**Realization.** Tabulate for each h and literal l the length b(h,l) of the longest initial interval of π_h on which l is true. On an active clause maintain the maximum of these lengths, starting with the first literal h itself and testing it too. At a complete close mark globally every row beyond the indicated prefix of π_h. This register only grows. Use precisely the sparse dictionary of global masks reached on prefixes of the listed words, at most 1+r², disabling the observer on missing transitions. No global alphabet test is needed now. The established prefix certifies actual truth for each unmarked row, even on unrelated positives. Every listed row remains unmarked on its own word.

The [R120a](../R/cycle120.md) complete crossings report the first literal first, with the same h on all reentries. Backtracking repeats only idempotent maxima until the reached prefix grows. An abandoned clause contributes no marks. Repeating a complete crossing adds no new mark because its order and maximum are identical. At first right scan, check the true maximum with overflow, require v_i equal to it and check current emissions via the union trie. Deliver an unmarked compatible candidate beginning on that scan, including acceptance on the final needed bit or one empty acceptance update. [PI-134](../../proofs/passive120.md) supplies the minimum remaining cost and success preservation. All operations except the final chain accompany e on its true rows. Include all 36 scan entries, shifted halts and marked widths.

More generally partition rows per h into at most w supplied groups, each with its own order tested by the algorithm. Keep one maximum for each group. The number of possible tuples in that class is at most (1+r)^w, hence polynomial at fixed w. These are independent choices for certifying different rows. There is no promise that an optimal partition is readily found.

**Transfer.** Under PB, use [PI-118](../../proofs/unknown95.md) with the polynomial marked cap chosen before the list. This gives a batch or a genuine listed timing or maximum escape, or an infeasible class certified on a nonempty subset of listed errors for the one-order test. A conflict before first sentinel against the supplied answer gives genuine errors directly. For supplied partitions test each group independently. An FP selector makes the guarded alternative effective. Verified use requires the corresponding proofs of supplied bounds, plus explicit array induction for peeling, crossings and trie output and [PI-89](../../proofs/induction65.md) conservation. These results give no unrestricted guarantee.

## G146c · Strict savings and an incompatible family

For r≥2 take names h, x₁,…,xᵣ and z₁,…,zᵣ. Row j makes h false, only x_j true among x names and z_i true exactly for j≤i. In F_i include for every subset S of the other r−1 indices a clause

    h OR (the x names in S in increasing order) OR z_i.

End F_i with units forcing every bit of row i. These unique answers all have the same width. For each forcing-unit class all rows with that unit go first. For h the increasing order works, and the empty subset clause forces every row preceding i to be ≤i. This order is uniquely required even after a simultaneous scrambling of the row indices.

D143d has K=2^r since U_{x_j} consists of all indices except j. R120a has H≥2^(r−1) since on F_r every row survives all h clauses and each subset occurs just before z_r. Thus even these actual prefixes can require exponentially many masks when the ordered procedure succeeds. This comparison is to specific observers. The size of the supplied words themselves is charged.

In contrast, in [G122b](cycle122.md) all key clauses demand that row i use its own x_i. No literal of such a clause is true in two listed answers. Even a single common occurrence forces every group of its header class to be a singleton. More generally, if a row subset I in one class is served with any recoding on that original list, the crossed-prefix matrix of G122b still factors through the physical control of the passive sweep. Its diagonal and triangular zeros imply at least 2^|I| states. Changing the order of candidates cannot repair G122b with sound first-scan offers on arbitrary positives.

**Exact partition obstruction.** Given any finite undirected simple graph on r vertices, make F_i contain h OR x_i, followed by a tautology on a common final name. In supplied row j set h false and x_i true iff i=j or i,j are nonadjacent, and set the final name true. In the h class a group admits an order exactly if it is independent. An adjacent pair fails whichever is later. Thus the least number of groups is the graph's chromatic number. This is a barrier for partition search with fixed supplied answers. Other answers could trivialize these formulas.

## G146d · Audit of [E143b](../E/cycle143.md)

I pass subject to [A139b](../A/cycle139.md)'s frontier semantics. A stale payload, misidentified fold or violated event bound would refute this review. At cold activation the previously delayed transfer starts at the actual cut. No incoming slot can already require spill. In hot mode each short slot has a fixed signed edge relative to that cut. Its absolute lower distance from the fold and side identify separate halves, even when arbitrary long-slot motion intervenes. At cut zero a base check resets the sign before the next operation. Preserve the other half when writing a split. On the first traversal beyond an episode frontier no incoming spill on either newly initialized half could survive a previous zero-count release. After counter overflow release is disallowed until the unconditional live final exit. The first anchor lag at activation is ≤10 blocks and becomes ≤20 on the next refill or release. The folded slot width is below the short primary width, so simultaneous input service, delayed eviction and signed payload exchange retain the stated maximum plus header terms. Recentring and sliding the entire auxiliary region with all markers are separately charged by the event sum. No universal overhead estimate follows.

**Reproduction.** Python 3 compares peeling against all permutations for every one-clause singleton truth matrix through four rows with nonempty columns. This checks the order algorithm only. The next test is to combine header orders with a certified failure before an incompatible emission, where G122b no longer enforces full off-list soundness.

```python
from itertools import permutations,product
n=0
for r in (1,2,3,4):
    for districts in product(range(1,1<<r),repeat=r):
        U=set(range(r))
        while U:
            i=next((i for i in U if all((districts[j]>>i)&1 for j in U)),None)
            if i is None: break
            U.remove(i)
        direct=any(all(all(districts[j]>>i&1 for j in perm[:p+1]) for p,i in enumerate(perm)) for perm in permutations(range(r)))
        assert direct==(not U)
        n+=1
print("G146",n)
```

Expected G146 50978.
