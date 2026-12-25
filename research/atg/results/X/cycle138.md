# X138 · Tracking a hidden work origin under arbitrary rewrites

Cycle 138. X for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), final update included, any verifying answer. Paper audit and mathematical proposals. No separation or publication priority assertion.

## X138a · Reaudit of PI-143 and X135

I pass [PI-143](../../proofs/trial134.md) with [X135a](cycle135.md)'s implementation details. I find X135c and X135d separately consistent under their stated hypotheses. A missing written cell, false anchor at a long excursion, damaged external trit or time overrun would refute this finding.

* An exit with distance L+1 on Z or L+2 in A minus input occurs **after** the last write on the old cells. The first such destination can be outside the encoded region. Restoration handles that by restarting on the next scan after applying the actual offset. For B=ceil((N+2)/L)+6 blocks the greatest center is B−7. Window radius three keeps the final record beyond all changes. Block 4 can enter the window, so preserve its first-slot flags as logical fields. The copied second strip is restored to Z before either raw half is installed on A.
* For X135c the descending restoration on A can read the preserved first strip without erasing it. The only old Z slots overwritten are the two serialized strips. Each logical record stores that particular slot's original contents in compressed form. Inward shifts undo the indexing changes, while edited halves retain the initial metadata. The walk of x≤N+1 steps across intact strips uses 2P>N+1. On the return, compare the *first-strip* marker on aligned scans, stopping before moving through it. Sentinel or site zero in logical coordinates requires the zero-length case. Restoring both original strips from right to left consumes only a fixed number of traversals.
* In X135d the temporary first mark lies in a verified blank, even when the next cell blocks the test. During the j≥i check count each successful A decrement by one input and Z step, leaving both idle on all probe actions. If j<i the traversed prefix is exactly the marked distance to undo. On a successful test the original A location j is indexed i in the first strip. The extra tail of this strip must be traversed at final restoration without moving A and must not enter the epoch shifts. Its end is distinguished from the normal last block flagged later by a separate input traversal. This construction does require a blank supply. No proof combining the two variants is used here.

Neither the existence of cheap trial locations nor a saving after repeated failed probes follows.

## X138b · A zero-delay work-origin certificate

For every valid q-state program, marked length m, and positive unary k,P,J polynomially bounded in m+k, a polynomial-time compiler monitors either or both work origins without any additional update. Here k is the batch parameter, P the stride and J the tally cap. It begins at the known origin. On each right departure from there choose the **written** trit a as the current color. Until the first overflow on that tape the monitor knows the truth of the hidden origin test at every scan including revisits. A false test with no overflow, extra action or superpolynomial table cost would falsify this result. Compare [E128a](../E/cycle128.md)'s read-only occurrence count and [R134b](../R/cycle134.md)'s ordinal editing.

Maintain x modulo P and, for the current work contents W, the count

    c = #{i : 0≤i<x, i=0 mod P, W[i]=a}.

Whenever x>0 the leftmost cell retains a, so c>0. At x=0 the count vanishes. From zero a stay or a left clip gives zero again regardless of write. Right departure resets a to the new trit and c to one. At a positive position a right step adds the indicator for the departure residue and the **new** trit. Stay leaves the count alone. A left step from positive x decrements the residue and sets a pending flag. On its arrival scan subtract the indicator for the new residue and the **scanned** trit before testing c or writing anything. All remaining summands were unchanged. A halt on a move needs no further test. This proves the claim by induction. The construction works even with independent adversarial rewrites and movements. Overflow disables only this certificate, leaving all physical data intact. Marker sparsity is measured in the actual instantaneous tape contents, not the number of visits.

Apply this simultaneously with [E119a](../E/cycle119.md)'s ordinary counters and caches. At a certified zero reset that tape's distance to exact zero. In lower-bound mode with bound zero, a positive tally certifies that even a left step succeeds, so shift the cache normally and retain lower bound zero. Only disable on overflow, and reenable if the original distance tracker certifies exact zero. On arrival the pending subtraction uses a known cache trit or an actual dispatch scan. No additional scan is needed. For certainty an unknown scan always begins a fresh block. A step unresolved by **both** trackers uses E119a's uncertain singleton and cache reset.

Use exactly E119a's orbit construction and shortest routes. Its proof still applies because the new monitor is updated on the simulated history, and every live block restores both physical tapes exactly. In particular on the actual trace with the modified rule, write U for missing scans, H for unresolved left steps, y for output length and B for the logarithmic radius. Then

    time ≤ min(t,(6B+7)(1+U+2H)+y).

H vanishes on each tape with no overflow. No partial obligation to restore an artificial marker survives overflow. The extra registers have O(PJ) possibilities per tape, keeping dispatch enumeration, 36 rows per state, shifted halts and marked widths polynomial. Under PB the [PI-132](../../proofs/original117.md) guarded use of this compiler admits the same partner alternatives as E119b. FP selection yields the corresponding generation. For verified selection prove the monitor invariant by length induction on actual writes and the represented prefix tally, then use the E119a checks and [PI-89](../../proofs/induction65.md) conservation. These are guarded paper implications.

## X138c · A gain exceeding the tag difference

For each k≥1 fix the A99 tag width as used by D101, h=24+9 ceil(log₂(2k)). A finite table with O(h) states on arbitrarily long positive words of length N ending in any such tag gains at least 2h(N+2) updates over E119a's actual schedule for fixed c,d and all sufficiently large admissible N. This separates those specific compilers. A lost wall certificate or early block break contradicting the saving would refute it.

Take repeated positive units on name one followed by the tag on that same name. On the outward traversal from left to right sentinel write a one on work one only on the initial departure. Move that head with the input, preserving all other cells. Return in step to the left wall, then make another outward input pass with 8h updates per edge, moving on the last of these updates and prescribing left on work one at every update. Work two stays throughout. Emit one and accept at the final right scan. Time is (2+8h)(N+1)+1, below Q(N) for large N.

For N above E119a's distance cap the first excursion loses its exact distance, and after the return the lower bound is zero. Every final-pass edge thus costs 8h uncertain singletons. With P=J=1 the one marker stays unique and all left clips are certified. At every fresh scan the final 8h-step group can be simulated immediately. For any whole ordinary block, including one starting during the return, replace all complete such groups by single input moves because neither work tape changes during them and both work heads stay physically fixed. No group can be split by a cache miss after its first scan. The endpoint cost is at most this schedule. On the first two traversals E119a incurs at least N+1 steps by fresh forward scans, and the modified construction spends at most 2(N+1) steps. Even allowing one further final step, (8h−2)(N+1)−1 exceeds the required gain. The formula family already has abundant slack. This is neither a worst-case lower bound nor an implication from PB on all programs.

**Remaining test.** A dense run can defeat the tally by writing the selected trit everywhere. Seek a no-delay certificate still valid after such overflow or extract paid work before the critical left moves. The unrestricted batch and independence objectives remain open.

**Finite check.** Python 3 checks the recurrence under arbitrary rewrites and clipping for depth six. It does not execute the native compiler.

```python
from itertools import product
count=0
for P in (1,2,3):
    todo={(0,0,0,(0,)*7)}
    for t in range(6):
        nxt=set()
        for x,a,c,w in todo:
            assert (x==0)==(c==0)
            for v,d in product(range(3),(-1,0,1)):
                u=w[:x]+(v,)+w[x+1:]
                y=max(0,x+d)
                b=v if x==0 and d>0 else a
                z=c+(d==1 and x%P==0 and v==b)-(y<x and y%P==0 and u[y]==b)
                assert z==sum(u[i]==b for i in range(0,y,P))
                assert (z==0)==(y==0)
                nxt.add((y,b,z,u))
                count+=1
        todo=nxt
print('X138',count)
```

Expected X138 38637.
