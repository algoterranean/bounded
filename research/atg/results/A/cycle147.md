# A147 · Review of the moving boundaries and a competing set of fixed boundaries

Cycle 147, A for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), exact marked [v1](../Z/cycle32.md), inclusive Q, any verifying answer. Paper audits and conditional comparison. No priority claim.

## A147a · Audit of [X145](../X/cycle145.md)

I pass the two-sided expansion. Any unrecoverable trit, illegal wall probe, missed final bit, or charge exceeding the announced budget would refute this audit.

The virtual slot x when a=x stores logical x+R. For a=x+1 it stores x−R. The cache in the former case lacks the upper endpoint and in the latter lacks the lower endpoint. Reading x gives the full closed window either way. When x=u the cut cannot be u+1 and when x=l−1 the cut is l. The block newly loaded in either extension lies entirely beyond the prior represented logical interval. The lower block can straddle the true origin, and then the missing slots are dummies. Detect the wall before any potentially clipped movement, including the test at the last loaded site. Every actual next scan is represented before dispatch. A left motion from x at the wall would require p below the wall and is impossible.

Changing cut on a right move writes logical x−R. Left motion or a stay writes logical x+R. Returning inward from just outside the initialized physical interval changes no slot because the cut is already at the desired boundary. After resetting the cut to zero, upper slots must be restored from largest to smallest and lower slots from smallest to largest. This overwrites only discharged records. Loading, each extension and restoration fit the explicit charges. The signed lag proof in [PI-147](../../proofs/local144.md) gives the R−1 discount. The funded check takes place before the next regular update and uses the increase of peak, at most one. In X145c, the interval estimate follows from D≤2P and D no greater than duration, so D−R+1 ≤ duration·(1−(R−1)/(2P)). The startup occupies a vanishing fraction of Q as k grows. The resulting bound applies just to those supplied successes.

## A147b · Audit of [PI-148](../../proofs/seams147.md)

I pass the moving-boundary construction. An address collision, failure at either orientation, charged seam count below the stated needs or inadmissible live termination would refute the conclusion.

* Initial central slots [−R,0) receive logical i−R. Initial central slots [0,R) receive i+R. At x=R with u=R, an outward entry has cut a=R and the physical address 2R holds logical 2R. After a rightward step this same address holds **logical zero**. On the return scan from R+1, with cut R+1, the slot still holds logical zero, even if its content was changed. A left exit writes logical 2R, so the whole right exterior has indeed become raw. A stay leaves a=R with the same raw representation. On the left at x=−R=l, the slot is central. With a=x it supplies logical zero and with a=x+1 it supplies logical −2R. The outgoing left step deposits logical zero in the central slot and arrives at x=−R−1 with cut −R. There the exterior slot supplies logical −2R−1, when real. A rightward return deposits that exact logical index and restores cut −R. No scan is assumed to equal the logical trit at x.
* If an exterior address i−R is missing but i is real, its lower-side data at i<a are dummies, while its upper-side values at i≥a may be essential. Store the latter in control. Clipping the physical cursor does not merge these virtual records. At a left boundary expansion the old exterior is raw, so the source below the wall supplies dummies. The new central addresses can overlap only the reserved hole, and all real accesses stay above the wall. Unknown left origins use X145b. In that case the outer represented interval is clipped and known before the next dispatch, including if its lowest site equals the wall.
* The expansion count on an unknown side can overcount an immediately terminating entrance, never undercount. A completed mapped trip costs two traversals of the extra gap plus a block migration, and at most one unfinished traversal and its cleanup per side remain. At a live exit the cutoff reset precedes central restoration. The distances of the two rewinds and final placements are ≤4D+2R before gap charges. The total ≤2000(R(1+C)+D) includes probes, fixed startup, all migrations and the central block restorations. The credit cap allows the potential increase of D by 2R and two count increases. This uses trial-level solvency, without requiring every internal movement to be paid that same instant.

## A147c · Simultaneous comparison on already specified traces

Assume both left certificates as in PI-148. Fix positive unary M polynomial in the parameters. There is a uniform family of M native compilers such that for every finite list of halting runs with h total trials, total regular dispatches r and total live exit displacements D, **one common family member** achieves aggregate service cost at most

    2000 ( hMR + 2Rr/M + D ).

The regular cost and ordinary outside behavior are the same as PI-148's unbudgeted version. Use supplied monitors independent of the family index and of service timing. This statement could fail if all members exceeded the bound on one fixed list. The index can be found by polynomial scans of supplied traces. The hypothesis does not supply it before seeing PB replies.

For member j in 1,…,M start with seams l=−jR,u=jR on each tape, and never move them. Initialize the enlarged central intervals by copying positive slots in increasing order from R sites farther right, negative slots in decreasing order from R sites farther left. Load the cache first. Read each R-block into control before copying. The copy writes no future source. Known wall information suffices even when the left interval contains unreal sites. Restore by the opposite orders. Storage is still O(R) symbols and counters of polynomial range through MR+P+2R. Travel for setup and cleanup, including at most one extra gap per tape on returning to zero, fits 2000(hjR+D) in aggregate. For every regular crossing of a fixed seam add at most R updates. This uses the same virtual dispatches in all members. No extra time is charged on other regular movements.

On each tape a virtual unit move crosses a seam of at most one member. The sum of regular crossings over the M members is at most 2r. Average and take the least total. Choosing M near the square root of r/h when available gives a different comparison from charging the actual peak or advancing a boundary at every return. With P sufficiently large, take cursor walks following 0, R, R−1, 2R, 2R−1, …, jR, jR−1 and back to zero. The moving right boundary suffers j increases. The fixed first right seam is crossed at most four times. Such cursor walks can be realized by a finite chain with an input movement at each step on a sufficiently long input. This is an overhead comparison, without a lower bound on the cost of the original SAT computation.

This fixed-list quantifier is essential. Adapting the trial list after the index is chosen invalidates the averaging proof. A verified first selector does not furnish the needed common traces. [PI-89](../../proofs/induction65.md) applies to the bounded crossing and comparison arithmetic on supplied runs. No implication to unrestricted PB or independence follows. A next step is an online switch that retains the comparison without selecting the traces in advance.

**Finite checks.** Python 3 checks every length-eight path of a centered cut, arbitrary edits, clipped addresses stored separately and seam counts. It does not simulate timing or policy selection.

```python
from itertools import product
n=0
R=2
for wall in (-7,-3,-1,0):
    for path in product((-1,0,1), repeat=8):
        p=x=a=total=0
        lo,hi=-R,R
        W={i:(i*i+i+1)%3 for i in range(wall,20)}
        C={i:W.get(i,0) for i in range(-R,R)}
        T=W.copy()
        for i in range(max(wall,lo),hi):
            T[i]=W.get(i-R if i<0 else i+R,0)
        for t,d in enumerate(path):
            addr=x-R if x<lo else x+R if x>=hi else x
            C[x+R if a==x else x-R]=T.get(addr,0)
            assert all(C[i]==W.get(i,0) for i in range(x-R,x+R+1))
            C[x]=W[x]=(t+W[x]+1)%3
            y=max(wall,x+d)
            a=x+int(y>x)
            T[addr]=C[x-R if y>x else x+R]
            C={i:C[i] for i in range(a-R,a+R)}
            if (x,y)==(hi,hi-1):
                for i in range(hi,hi+R): T[i]=T[i+R]
                hi+=R
            if (x,y)==(lo-1,lo):
                for i in range(lo-1,max(lo-R,wall)-1,-1): T[i]=T.get(i-R,0)
                lo-=R
            total+=sum({x,y} in ({j*R-1,j*R},{-j*R-1,-j*R}) for j in range(1,6))
            x=y
        assert total<=len(path)
        n+=1
print("A147",n)
```

Expected A147 26244.
