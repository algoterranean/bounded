# X133 · The last possible trigger

Cycle 133, X for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Exact marked [v1](../Z/cycle32.md), inclusive Q and every verifying answer. No separation hypothesis. The last section concerns detection of a qualifying suffix on the supplied program.

## X133a · Audit of [PI-142](../../proofs/terminal132.md)

I pass under its monitor and terminal hypotheses. A missed historical trit, a delay at the last update or a hidden absolute-position counter would falsify this review.

* An origin test on the confined head uses [PI-125](../../proofs/unit110.md) before destroying the local data. Repeated left tests with a final test at the farthest reached site, right motion through the center and back, and retaining the clipped offset fit 25(N+L+2). During measurement keep the trigger state and omit all logical updates, including the triggering row itself. The other work head's probes do not change logical data. The count after the first origin is reached has a sign specifying which head arrived first. On the confined tape the mark belongs on the **first departing** site. After i input decrements, step back one site before reading. The i scans through the mark generate exactly i right moves of the input. For i=0 do neither operation. No probe touches unwritten mark data.
* In the first strip pass the left-sentinel observation at A coordinate i determines the start flag, even if i was itself a sentinel position. The later sentinel occurs at coordinate i+N+1, so the first strip covers every block of the second strip. The latter extends six whole blocks beyond the final input block. Hence all coordinates needed by the radius-three window are present. Serializing only from block four leaves at least one physical slot per strip even for the empty word. The last-slot indicator and first-slot mark can coexist in their two reserved trits. A copied first-slot mark overwrites the old A data only after the second strip is finished. Both rewinds use initialized leading trits only. The first mark is distinct from the second one.
* The two displaced work positions being combined belong to the **same coordinate block**, not to an unknown shifted segment. Input factor count times the second raw half-block count fits the stated capacity with exponential slack. Code bits for origin, current input offset, endpoint padding and marks have room. At each epoch both virtual positions lie within two blocks of the initial center, and the new center differs by at most one. Thus the radius-three intersection includes all writes. The first left move and reverse exchange cost d+1. Even including dispatch and finishing, d+3≤.91L. The partial terminal epoch can emit and halt without a shift. The enumerated relocation costs sum to 286(N+L+2) before spare allowance. The marked table contains O(L) bits and trits of temporary state plus polynomial counters and monitor choices.
* With previous emissions irrevocable, the rest of the answer still costs at most N updates. Consequently .09S≥2h(N+2)+401(N+L+2) is sufficient. The virtual tag must be outside the entire recompiler so that the later physical input sweeps see the proper length and data. No detector for successful suffixes is implicit in this calculation.

## X133b · Audit of [D129a,b](../D/cycle129.md)

I pass both scout claims on the stated first-scan controller promise. A row mismatch on a promised success, unsupported sorting of a partial pair, or two different labels producing the same purportedly eligible failure would refute the review.

For D129a the input cursor is on the next not-yet-requested position. Its first scan of the right sentinel after the last data request can provide the first pending bit. If the logical program would succeed then it must still spend at least the reported output cost. On an abstention, waiting at that physical position is free during the intervening logical updates. The first request of the sentinel aligns the heads before executing that very row. The counter sweep in X121b can ignore repeat data as specified. This is a property of that choice of rows.

For D129b queue occupancy through activation is exactly the number of nonrequests so far unless the physical suffix is exhausted. One can store a sentinel flag separately if the last data bit fills the queue. On each subsequent request consume one raw position and output the corresponding bit of the prepared pair into the simulated input. Unequal literal lengths pose no issue because **all** raw positions of the pair are consumed before testing the next pair. A pair already begun before activation is never altered. The preactivation prefix determines the synthetic controller history up to activation. Reading the sorted word back therefore gives the same activation point, and later eligibility is preserved under the involutive swap of two different literals. If all r pairs exist the resulting word identifies the label regardless of whether the solver actually requests all those positions before halting. A full bounded trace is required for the violating-controller alternative. No computational success on an inadmissible controller is presumed.

## X133c · A successful run with no sound early trigger and an expensive scout

There is a fixed valid native table e with both of the following properties. Fix k, the prescribed h-bit tautology tags of [A99](../A/cycle99.md) with a common first sign, and any fixed radius L≥1. Pick one such tag T. For arbitrarily large r there are 2^r positive words of length N=33r+24+h ending in T.

1. Each is solved exactly at Q(N) and admits PI-142's geometrical trigger from the start, with tape two stationary and tape one synchronized. Nevertheless **every** causal monitor sound for the two geometric promises on all sufficiently long successful T-extensions can fire on these words only at the very last update, or never. No state bound is required. Causality means access to prior rows, state and current scans as in PI-142. Even if told N, a sound monitor cannot meet the sufficient savings threshold.
2. Any D129a or D129b controller faithful on just these 2^r successes has qS≥2^r, where q is the number of states of e. This lower bound allows knowledge of N and T.

An earlier sound trigger, faithful smaller controller or wrong deadline would disprove the respective conclusion.

**Table.** Use the positive-first version of the tags. Take [X119b](cycle119.md)'s schedule with the exceptional delay disabled. Start right-left-right, accepting the empty input on its early sentinel scan. On data phase i process the new bit and travel from i to zero and back, using a mark on work one at i. Erase it, make one extra left-right pair and advance to i+1. All input movements are mirrored on work one. Its ordinary contents are blank. Use the finite parser tracking both possible answers on name one. At the first right sentinel emit any surviving bit and accept. Other names need no success guarantee. On nonempty successful fragment inputs the number of completed updates before this scan is

    3 + Σ_{i=1}^N (2i+3) = Q(N)−1.

Keep work two blank and stationary until a **negative first literal** of a clause is detected by the forward parser. Then move it right on every remaining update. Add a finite redundant copy of each destination, indexed by the raw bit on every descending data scan. These copies behave identically thereafter except that later scans set a fresh index. This does not alter the clock. All symbols, moves, 36 rows and marked destinations are ordinary v1. The resulting state count is constant, independent of the number of tags or clauses.

**Tests.** Use r successive clauses (+1,−1,±1), the signs chosen independently, followed by W=(+1,−1) and T. Every answer bit verifies. None triggers the second movement. For any such word F, append W′=(−1,+1) and T. On this longer successful word the row history and scans until the first right-sentinel scan of F are identical. Work two will later leave any L-band about its stationary location. Nor can work one be designated confined because it subsequently traverses the entire input range. Any earlier declaration on F would therefore be unsound. The last scan has S=1 and can itself be recognized, making the bound sharp.

If N is supplied, replace W by W′ in place. The first differing scan is at p=N−h−18, the sixth raw bit of the clause, well after startup. The same impossibility holds before that scan since the remaining sweeps on the altered word have unbounded length for fixed h,L. At that scan or later there are at most

    Q(N)−Q(p−1)+1 ≤ 2(h+19)(N+2)+1

updates left. Even nine percent of this is less than 2h(N+2) for h≥24. The deadline slack is zero on both tests. This argument permits a different monitor for each tag.

**Scout bound.** Immediately after the first new scan of position N, on the descent at position N−1, all 2^r tests have identical work tapes, work positions and output. No right sentinel has been requested. Until reaching zero every scan is now a repeat. If the controller and simulated state coincide on two tests, determinism forces the same literal actions on the entire descent. But two different sign sequences require different destinations on a repeated sign bit. Hence qS≥2^r.

The example rules out automatic inference of the terminal promise and bounded scoutability from success on arbitrary long name-one extensions. It leaves unrestricted PB ⇒ Many open. A semantic compiler can erase the redundant state, detect the irrelevance of the blank second tape, or directly solve this fragment. A next test should require sparse failures on the full positive challenge universe and invariance under deletion of redundant control. No priority assertion.

**Control.** Python 3 checks the schedules and the location of the last possible discriminating scan. It does not simulate the full recompilers.

```python
checks=0
for r in range(1,60):
    for h in range(24,240,9):
        n=33*r+24+h
        p=n-h-18
        assert 3+sum(2*i+3 for i in range(1,n+1))==(n+2)**2-1
        s=(n+2)**2-(p+1)**2+1
        assert 9*s<200*h*(n+2)
        checks+=1
print("X133",checks)
```

Expected X133 1416.
