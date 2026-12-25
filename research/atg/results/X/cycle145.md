# X145 · Two-sided expansion only on the first visit

Cycle 145, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Native marked [v1](../Z/cycle32.md), inclusive quadratic deadline, any satisfying answer. Paper audit and proposal.

## X145a · Audit of [PI-147](../../proofs/local144.md)

I pass as stated. An incorrect cut, inaccessible left cell, charge exceeding prior savings in the funded version or violation of the path inequality would refute the review.

At a=x−1 the scanned slot holds logical x. At a=x it holds logical x−R. Both cases supply the same entire window. A fictional negative trit can be represented by a dummy in a physical shifted slot. The controller knows which negative coordinates exist from the initial probes. At x=H+1 the left threshold x−R=−2B−1 is strictly below any allowed endpoint including the first departure. Thus lower clamping cannot frustrate the required left step. Rewinding left from x to x−1 writes logical x in its own place. A stay on H+1 restores that slot even when a=H+1, with the cache now exactly [−2B−1,H]. The descent writes only real trits. It can turn at the lowest site using a stay when necessary.

For a suffix of r physical moves with sign σ the signed logical displacement equals r plus the change in σ(p+H+1−x). At the corresponding window event this signed error is H+1 or H. At the suffix start it is nonpositive. The sole exception to the preceding-stay reasoning, negative error at the lower clamp, cannot immediately precede leftward physical motion. External events pay a complete dispatch each by their terminal update. This establishes the stated score with no amortization over future runs. Credit should be interpreted as remaining after the 100B service reserve. At the next boundary D grows by at most R since the initial p lies in [x−R+1,x] and the final p in [x−R,x+1]. Thus 4(D+R) covers even the immediate next live restoration. Admission funds the first dispatch and saturation retains the reserve.

## X145b · Two-sided trial with a charge for peak cursor excursion

Fix any logarithmic integer R≥2 and unary polynomial P≥R in m+k+2. Use PI-147's arbitrary disjoint monitored trials, but now both heads may each travel to **either** side in [−P,P] relative to launch. Stop also on the first departure. For each trial let s be logical updates, r regular dispatches and W the greatest absolute relative **physical cursor** position on either tape at a regular boundary, including the last. Exclude service movements. A uniform FP compiler preserves every halting execution of length t with time at most

    t − Σ(s−r) + 1000 Σ(R+W).

Here r≤V as in PI-147 with interval discount R−1 and both directions. There is also a never-slower version with credit-based stops below. A stale cell, incorrect relative wall decision, unpaid expansion or excess cost disproves this claim. Unlike PI-147 a long excursion that returns home is still charged once. There is no charge per subsequent visit to that span.

**Layout.** Use the centered cut of [PI-125](../../proofs/unit110.md) with an even length cache, independently on each work tape. Begin at relative x=p=a=0. Load the 2R original trits of [−R,R) into control using restoring probes on the left. Return to zero. Use dummies below the real origin. At cut a=x or x+1 the cache is [a−R,a+R). Initialize a possibly empty interval [l,u) of physical slots, initially l=u=0. For real slots i in this interval store logical i−R when i<a and logical i+R otherwise. Thus [l−R,u+R) is represented, and all real cells outside that larger interval still have their original values. A missing physical slot below the wall would hold only a dummy. Always l≤a≤u.

**Extend before dispatch.** If x=u, then a=u. Read the R original cells starting at u+R and copy them into the physical block starting at u. Raise u by R. If x=l−1, then a=l. Read [l−2R,l−R), using restoring probes through the first real origin, and copy to [l−R,l) wherever the destination exists. Lower l by R. These walks start and end at x. All copied sources lay outside the old represented interval. The destination cells were already represented elsewhere, even at initialization. Probe the lowest inspected site too. Thus inside the represented region the exact left wall, or its absence, is known. Each side grows only on first entry to a new physical block. No dormant slot needs to be maintained at an unbounded distance.

**Dispatch.** The current scan completes [x−R,x+R]. Start with |p−x|≤R−1 and follow PI-147's external events, replacing the work events by p=x±R. Include the triggering row. Move x one step toward the updated p. Right movement leaves cut at old x+1, writing logical x−R. Left movement or stay leaves cut at old x, writing logical x+R. Retain the other 2R trits. These rules restore the lag bound and cannot move a real cursor left beyond the wall. The current input and emissions are serviced exactly as in PI-147. The backward suffix argument now uses signed error σ(p−x), ending at R−1 at a work event and starting nonpositive. Position counters fit through P+1 for p and x. Slot endpoints need a further R. Repeated augmented states before the next event cannot occur on a halting trace. Compile all dispatches, including monitor states and O(R) trits, in polynomial time with the 36 rows and full destination widths.

**Restore.** Return x to zero by the same exchanges without logical changes. If x is just outside the initialized interval on exit, take the initial inward step literally preserving that slot and the cut, since the cut is already at the desired boundary. At zero take a stay exchange if necessary to set a=0. Slot zero is initialized by the first dispatch. For right slots copy blocks of R trits from farthest to nearest, each to its own logical positions R farther right. Do the same on the left toward more negative indices, omitting unreal destinations. Reading each block first protects against overlap. At each copy the potentially overwritten slots farther out have already been used. Install the cache at its true positions and walk to p. All edits, including those on the last departure, are now present. No logical scan is needed at p until resumption.

**Cost.** On each tape the two sides together use at most 2+2W/R blocks. Loading uses fewer than 40R steps. Each expansion costs at most 40R with a restoring test at every potentially clipped site. For restoration the cursor rewind uses W+2 steps. Walk from zero to the farthest block of each side then process consecutive blocks inward. Per block at most 10R steps suffice to read, write and move to the next, since clipping is known and all transfers span one block width. The two outward walks cost at most 2(W+R). Final cache installation and positioning cost at most W+12R since |p−x|≤R−1 at live exit. Even sequential services on both tapes fit the stated bound. Trigger at credit ≥1000(R+1), debit 1000R immediately, require ≥1000 before each dispatch and debit 1000 only on an increase of W. Credit the actual skipped steps. Saturate at 1000(P+R+2). At any earlier stop restoration is already funded by the cumulative debits, since W grows at most one per dispatch. Halts release the verdict immediately.

Consequently slack plus the resulting net gain can pay the tag difference in [A99a](../A/cycle99.md), with the same PB, effective and verified guarded qualifications as PI-147. The exact credit and array claims use polynomial-length trace inductions as in [PI-89](../../proofs/induction65.md). No forced supply of initial credit or recurring U-turns has been shown. A next test is a two-sided charge depending only on final displacement.

## X145c · A gain beyond the tag cost on long two-sided sweeps

Let k grow, use D101's h=24+9 ceil(log₂(2k)), and let N=15k+h. Take k positive units on variable one followed by any one of the prescribed h-bit tags. Use a finite chain of Q(N) states, all scans filled, one table per k. Put R=10h, P=N. First use 1000(P+R+2)+1 stationary silent steps to fund the cap by a single ordinary collapse. Move both work heads right N times. Start a single trial at that location. Through the penultimate action cycle the first head between relative positions ±P and the second with opposite phase, starting from zero. Reverse immediately at each extreme. Keep input fixed, writing arbitrary predetermined work trits. On the last action emit one and accept. This is an exact-clock success. All constants defining the monitor and chain fit polynomial size in k, and R is logarithmic. The second head and first may both reach the true origin. The prepayment and cap suffice throughout as W≤P.

Trial length s satisfies s/N²→1. In any scored interval D≤2P, so D−(R−1)≤D(1−(R−1)/(2P)). Only the final unassigned step can contribute. Hence the gain from the trial alone is at least

    s(R−1)/(2P) − 1 − 1000(R+P).

Dividing by Nh gives a limit of five, exceeding the required tag ratio tending to two. The startup credit alone divided by Nh tends to zero. These tables exercise the transfer estimate on successful tagged computations. Their easy predetermined answer could equally be printed directly. This shows a net gain for this compiler, with no claim of a hard SAT instance, sparse errors or universal coverage.

**Finite control.** Python 3 checks two-sided extension and raw restoration with ternary edits on bounded walks, including off-center cursor schedules. It does not check the whole compiler. Expected X145 21870.

```python
def run():
    from itertools import product
    tests=0
    for R in (2,3):
        for origin in range(-4,1):
            for path in product((-1,0,1), repeat=7):
                p=x=lo=hi=a=0
                W={i:(i*i+origin+i)%3 for i in range(origin,20)}
                V=W.copy()
                C={i:W.get(i,0) for i in range(-R,R)}
                def move(d,edit=None):
                    nonlocal x,a,C
                    b=C.copy()
                    b[x-R if a==x+1 else x+R]=V[x]
                    if edit is not None: b[p]=edit
                    a=x+int(d>0)
                    V[x]=b[x-R if d>0 else x+R]
                    C={i:b[i] for i in range(a-R,a+R)}
                    x+=d
                for t,d in enumerate(path):
                    if x>=hi:
                        for i in range(x,x+R): V[i]=V[i+R]
                        hi+=R
                    if x<lo:
                        for i in range(x,max(x-R,origin-1),-1): V[i]=V.get(i-R,0)
                        lo-=R
                    val=(W[p]+t+1)%3
                    assert C.get(p,V[x])==W[p]
                    W[p]=val
                    y=max(origin,p+d)
                    move((y>x)-(y<x) if t%3==2 or abs(y-x)==R else 0,val)
                    p=y
                while x!=0:
                    d=(x<0)-(x>0)
                    if lo<=x<hi: move(d)
                    else: x+=d
                if a!=0: move(0)
                for i in reversed(range(hi)): V[i+R]=V[i]
                for i in range(max(lo,origin),0):
                    if i-R>=origin: V[i-R]=V[i]
                V.update({i:v for i,v in C.items() if i>=origin})
                assert V==W
                tests+=1
    print("X145",tests)
run()
```
