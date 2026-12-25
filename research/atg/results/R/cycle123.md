# R123 · Crossing the mask cuts with writable tapes and arbitrary early output

Cycle 123, R for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary marked v1. Q(n)=(n+2)² inclusive. Accept any satisfying answer. T=universal PV₁. No separation premise.

## R123a · Independent checks

I pass [G122b,c](../G/cycle122.md). In the common header, mode zero forces one x and all key bits false, mode one forces no x and exactly one indicator per key pair. The selector imposes no constraint in mode one. Splicing after S to the suffix of T removes all key tests indexed in (S,T]. The merged clause still tests the key S and misses x_i when i is in T outside S. Thus key T is an available alternative answer, while copying y_i is invalid. Appending a block label to the key separates this pair from every clause in another block. The common control state at the cut determines the **whole row** of the product matrix including the evaluations for all selectors. No multiplicative state factor per selector is needed. If pre-sentinel work moves or writes were allowed without charging stored data, this factorization through control alone would fail. The padding bound keeps the crossed continuation away from every changed input cell during the allowed post-sentinel updates. Reverse reading after identifying the selector verifies the actual candidate, including the required maximum.

I also pass [L121b](../L/cycle121.md). Counts alone suffice for suppression because equality of an offered bit to **every** valid answer forces equality on every successful logical run. A suppressed bit frees the physical slot immediately, even on the last data scan. Once the logical count reaches M, any lead has vanished. Suppression may continue past the sentinel but new offers stop there. A silently changed bit of the purported oracle or an offer valid only on the listed words would invalidate this reasoning. The extension argument applies at the current maximum visited position even when the current scan is a repeat, since all observed data are in that initial interval. No EF certificate follows from the semantic requirement.

## R123b · Active execution cut bound

Take the [G122c](../G/cycle122.md) construction on a blocks of r indices each, a a power of two. In every test clause insert just before the cut a common guard consisting of positive copies of a new variable g, with an earlier common negative unit on g. Give g the next index. Choose at least one copy and enough copies for ≥L raw guard bits, L≥0 prescribed unary. This changes no logical test and appends a common zero to every answer. All crossed words have the same maximum. The fixed after-clause padding may be omitted.

Let c be **any** q-state native table. In one block choose a set I of at least two indices on which c succeeds by Q. For every subset S of I cut the run at first arrival immediately after the corresponding guard, before scanning the first suffix bit. These arrivals exist. Halting before a cut would give a common output on all indices in I, yet their unique answers differ.

For every such cut and i in I assume the continuation through accepting halt never goes more than L input steps in coordinate distance to the left of that cut. At cut S, count the union over i in I of the distinct physical work cells scanned in the continuations, with the two tapes distinguished. Let d bound this count at each cut. Then c has at least

    2^|I| − q (d+1)^6 3^d

distinct witnessed misses on explicit positive crossed words. There is no requirement of global soundness, silent output, passive control, synchronized deadlines or unmodified work tapes. Fewer misses with the stated hypotheses would refute the claim.

**Records.** Until the first arrival at S the run is common to all i. For each work tape take the left and right extents of the scanned suffix interval relative to the cut position of that work head. Its entire interval is scanned in the union, by nearest-neighbor movement. Store four extents, the control state, the two work positions clipped above at d, and the initial trits of both intervals in order. No unread blank or other cell is presumed. There are at most the subtracted number of records. For each tape one of the continuations realizes each extent, hence if the union has >d cells then one continuation scans >d/4 cells across both tapes. For this last fact one can partition the union into its four one-sided intervals assigning the center to one side of each tape.

**Collision.** Suppose S precedes T and has the same record. Choose i in T outside S. Follow the prefix ending at S with the suffix after T and selector i. Simulate c on this crossed input. Up to the cut the trace agrees with S. Thereafter it follows the T continuation on i. Indeed the common guards make every accessed input scan identical relative to the cut. Neither run can reach the left sentinel in those guards. Every work scan matches by the recorded relative intervals and the actual writes. A clipped work position equal to d is far enough, since scanning d+1 cells on one tape would already exceed the union bound. A last unscanned movement on halt cannot affect the verdict.

The emitted suffix is identical to that of T. Before each cut the emitted string is a prefix of y_i by original success. If the two lengths differ the crossed output has the wrong length. Otherwise the preprints coincide and y_i fails the merged clause. Key T gives a supplied alternative witness, with g false. Even if the crossed halt occurs after its own deadline, the earlier frozen success check cannot be true since the machine's first halt accepts an invalid output. This is why **no deadline slack** is needed here.

For each record pair each member except its last with that last member. Distinct pairs omit distinct key intervals from the ordered list of all key tests. In the merged clause the test of S remains intact. Therefore the words are distinct even when selectors coincide. This proves the count by summing the excess multiplicities. This direct packing argument replaces an exact row factorization by a collision-to-error implication. It charges arbitrary nonlinear work encodings through reachable trits and head distances.

## R123c · One polynomial test on an arbitrary table

For any fixed positive integer C, given c and unary K≥1,L≥0, let

    d=C bitlength(q+K+2),   V=q (d+1)^6 3^d,
    r=2 bitlength(V+K),     a the least power of two with ar≥2K.

Construct the preceding family and run c through Q on all ar inputs. Either obtain K distinct genuine misses of c, or exhibit an actual success and a cut after which the input returns more than L cells to the left, or an actual success and a cut after which >d/4 different work cells are scanned. With fewer than K initial errors more than half the words succeed, so some block has at least r/2 successes. Take these for I. Test all suffixes above. If no escape occurs then their unions obey the cap d. Now 2^|I|≥V+K and the displayed count suffices. The new misses alone may replace the initial ones.

All loops, guard lengths and clause counts are polynomial in marked size plus K+L since C is fixed, 2^r is polynomial and each literal takes O(ar+log a+r+1) bits. The construction is deterministic FP. T verifies the guarded alternatives by scanning the explicit trace intervals and sorted records, comparing cut-relative simulations through the shorter of the crossed deadline and the simulated halt, and [PI-89](../../proofs/induction65.md) conservation. No first-miss selector is needed.

Compare [D111](../D/cycle111.md)'s frontier argument. A large number of distinct scans alone does not require reading information left by earlier actions. Even writing useless blank cells may meet the escape, and a head could recross the guard without solving a difficult problem. There is no inference to unrestricted Many, PB or either nonproof. The next target is charging independent information actually retrieved from the pre-cut data. No novelty claim.

**Reproduction.** Python 3, assertions on. This verifies distinct surviving key sequences for a sample of record partitions. The native simulation remains a paper proof. Expected R123 501.

```python
checks=0
for k in range(2,9):
    seq=sorted(range(1<<k),key=int.bit_count)
    for cap in range(1,len(seq)):
        keys=set()
        for j,S in enumerate(seq):
            h=j+((len(seq)-1-j)//cap)*cap
            if h==j:
                continue
            T=seq[h]
            assert T & ~S
            keys.add(tuple(seq[:j+1]+seq[h+1:]))
        assert len(keys)==len(seq)-cap
        checks+=1
print("R123",checks)
```
