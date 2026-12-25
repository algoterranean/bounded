# X113 · When even the auxiliary control really needs n log n states

Cycle 113, X. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1, arbitrary verifying answer and last update Q(N)=(N+2)² included. No separation premise. Paper audits and proposed restricted lower bound.

## X113a · Audit of [PI-127](../../proofs/merge112.md)

I pass the additive compiler, including the sharper constant in [L112a](../L/cycle112.md). At time d the physical head has seen positions through d−1. Even when the next physical scan is the actual sentinel, the known virtual scan at any strictly smaller position is correct. The crossing adjustment can only occur at distance one, yielding equality after a stay, with the new input symbol available on exactly the next update. No state needs to distinguish stale simulated halts along a common continuing route since these were released on their first divergence. A held matching halt has its bits retained. On other words release at the latest by the sentinel scan and on subsequent live halts include that update's output directly.

At each dyadic parent, adding h to l+h−2 and h/2 to l+3h/2−2 gives the same join time. The total number of moving or waiting time slots at one level is at most 3P/2, P the rounded number of leaves. Including the comparison, finish and final catch chains fits both constants. In the incompatible case the first excess output bit is at index |a|+1≤n+1, so the contradictory unit takes at most 3(n+5) bits. No escape from the horizon follows without the stated inequality. A failed synchronization or cost overrun refutes this review.

## X113b · Audit of [E112](../E/cycle112.md)

I pass E112a–c. In [PI-126](../../proofs/path111.md) the greedy peel can leave a simultaneous work event uncovered when paid by an emission or input move. The last uninterrupted signed cursor motion starts after lag of the opposite sign or zero. Thus the displacement pays its entire length with the stated penalty. The [D111](../D/cycle111.md) exclusion count allows all impossible summaries and still fits. A bit on a departure belongs to the visit that was tested.

For E112c pass two starts at N+1 on tape one, so the subsequent starts descend to zero on pass N+3 inclusive. In pass three the parser can ignore x units until the first nonunit, then use y units only, which stay in their original order. The appended tags are nonunits. Pass five holds one pending bit across all later passes, and all ordinary stored bits on tape two are distinguishable from the blank sentinels. There is no need for a simultaneous check of the last output against a future scan. Counting the first D descent moves that reach distance D leaves at least N+1−D entire passes starting at that distance or more. The timing and motion bounds hold. A count discrepancy, missing refill information or failed legal family member would refute the claimed audit. The explicit sequence forces heavy travel but also admits obvious recoding.

## X113c · Sharp state growth for faithful monotone return

Consider routines that scan the prescribed F at full speed to the first mismatch, follow the original work updates and output events exactly on mismatching runs, keep the physical input stationary or moving left after mismatch until it meets the virtual head, and follow the virtual head thereafter. Before the meeting it must stay strictly ahead. The state may be reused across different times, positions and input symbols. **No projection from control state to virtual time is assumed.** Even on positive alternatives solved by the original table, such a routine can require Ω(n log n) live states in total where q=O(n). Thus the extra over q is also Ω(n log n). Unlike L112a's count of pairs, this counts control states by distinguishability on periodic input.

Take a positive unit on m as F, of length n=3m+12. Use a table never moving or changing either work tape. Put v=floor(n/4) and U=floor(4n/5). On the inputs below it moves right to v, parks there through time 2n, emits a single one at update U and otherwise emits nothing through time 2n. It then moves right to the actual sentinel, counting position, and rejects at length n. On a shorter positive unit of length 3j+12 in the range below, it emits j−1 further ones and accepts. All counters are separate finite chains with O(n) total states, using a shared countdown for the final bits. Reject at a cap on longer words. These alternative runs take O(n) updates on words of length Ω(n), well within their clocks. The missed F has the compatible all-ones witness.

At each time t divisible by three in [2n/3,3n/4] choose all discrepancies

    d=t−3·3^i,    i≥0,    6·3^i≤n/8.

These are realized by the positive units above with j=(d−9)/3. The third bit of the earlier delimiter is the first changed bit. The physical position x at t belongs to [2d−t,d]. These intervals are disjoint for different i, all above n/2. No catch is possible by time U, since even moving straight left from d gives position at least 2d−U>v.

Classify these histories by x modulo three and whether x=d. Two in the same class with the same control state read identical scans while moving left or staying down to v. Indeed at the mismatch the bit is one, and everywhere below d down to v the periodic stroke tokens agree at equal residues. A first left move from paired mismatches enters those periodic stretches simultaneously. Both work tapes are blank. If the two times differ, the next emission must occur after different delays, impossible by determinism before either can catch. If the times coincide then the positions are different. Until the end of parking the smaller position can get no lower than v, and the larger retains its strictly positive offset. On update 2n+1 the scans still agree, and the larger position must stay or move left since it is ahead. If the smaller is at v it must instead move right. Otherwise continue until the first meeting of the smaller head, forced by rightward virtual motion before the smaller discrepancy. The same contradiction applies on the next update. In this continuation positions remain between v and their respective d, so no changed suffix was used.

Thus within each class all selected histories require distinct states. There are at most six classes and Ω(n log n) histories. A violating compiler would falsify this result. Delayed emissions, changes of representation on work tapes or a different physical route are outside the theorem. In particular this is no general lower bound for repairing that easy unit or for the SAT-search task. Compare [distinguishable continuations](https://theory.stanford.edu/~trevisan/cs103-14/lecture15.pdf#page=1), [D94](../D/cycle94.md) and L112a. No priority claim.

### Control

Python 3 with assertions, expected X113 128. Tests the separation arithmetic only.

```python
for m in range(256,384):
    n=3*m+12
    for t in range(3*((2*n+8)//9),3*n//4+1,3):
        h,last=3,t+1
        while 2*h<=n//8:
            d=t-h
            assert d<last and 2*d-t>n//2 and 2*d-4*n//5>n//4
            assert d==3*((d-9)//3)+9
            h,last=3*h,2*d-t
print("X113",128)
```
