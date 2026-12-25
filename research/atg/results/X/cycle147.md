# X147 · Return seams, clipped storage and the final step

Cycle 147. X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Native marked [v1](../Z/cycle32.md), full acceptable-answer set and inclusive Q. Paper review of PI-148's proposed adaptive layout, conditional on the boundary convention below, plus a separation example for the estimates. Compare [X145](cycle145.md) and [PI-147](../../proofs/local144.md).

## X147a · Audit of adaptive expansion

For every X145b trial use a certified launch distance on each left side, either exact through P+R or a lower bound of P+R. The centered cache admits an implementation with regular count r as there and additional time

    O(R + R·c + D)

for D the greatest absolute logical displacement at live exit (zero on halt) and c the total number of completed outward and back crossings on the two tapes, counted in pairs on each side through the regular portion. The implicit constant is absolute. A stale trit, displacement mismatch, unauthorized wall observation or extra cost depending on the farthest excursion refutes it.

**Two indices.** Slot i is at physical coordinate i−R on the left of l, i in [l,u), and i+R on the right starting at u. A slot stores logical i−R for i<a, otherwise i+R. The moving cut a=x or x+1 follows the virtual cursor x. Initially [l,u)=[−R,R), a=0, so the exterior is raw. Read the initial cache before overwriting the central slots. Each external slot and the cache supply the same X145b trits as in the ordinary representation, regardless of how many excursions are underway. The address map leaves two gaps with no authoritative contents.

A crossing of a gap needs one regular departure and at most R additional moves. Perform the original action on departure. Preserve all trits on the remaining gap movements. Pause the other cursors, simulated state and monitor until those movements end. A halt can omit them. Outward departures that have not returned number at most two jointly, since neither tape can be on both sides of its center. Hence the number of gap crossings through regular operation is ≤2c+2.

**Reentry.** At the first right return, x=u−1 and a=u. All right exterior slots i≥u once again represent logical i+R at that very raw address, including every edit to the distant region. Copy the next R such trits down to the gap [u,u+R), increase u by R and return to x. At a left return x=l and a=l, all i<l again represent logical i−R at the raw address. Copy the preceding R slots into [l−R,l), taking dummies for unreal sources and omitting unreal destinations. Decrease l by R. Neither copy changes the cut or touches a still-authoritative exterior record. Each costs O(R), and neither assumes complete excursions of the *other* head.

**Hidden wall.** For exact wall w≤0, x never moves below w. If x<l and x−R<w, keep the record for x in control and the physical head at w. At most R possible real cursor positions need this, all in [w,w+R). Such exterior slots begin as dummies but may contain real trits for i≥a while the cursor is farther left. On a step between two such positions update control and preserve the physical cell. In particular the transition between x=w+R and x=w+R−1 can be a physical stay. The slot at physical w must retain its own meaning when reading from control. Upon returning to l every simulated unreal address to its left again represents a dummy. If l≤w no further left crossing is possible.

**Endpoint caution.** A launch lower bound P+R just suffices on regular *scans*. The action exiting at −P−1 could otherwise require the address −P−R−1. A literal outward physical left step from −P−R then clips for actual launch P+R, but succeeds for launch P+R+1. A blind inverse movement would give different relative endpoints. For example force virtual x to −P by P external left movements, then leave on the next. Suppress the final virtual cursor motion on both tapes when stopping on a live exit, storing edits by a stay exchange at the old x. Retain the actual final logical p independently, now within R instead of R−1 of x. No scan of the logical destination is needed, and p≥−P−1 is real under the certificate. This exception costs nothing in the path inequality because the last dispatch is peeled separately. Alternatively strengthen the launch bound by one. For small exact launch distances the clipped-slot convention above already handles this case.

**Return.** Rewind virtual x to zero using ordinary exchanges, omitting further expansion. Each tape then crosses at most one gap and needs at most D+R cursor moves plus a final stay to restore cut zero. Only the interior [l,u) remains out of place. Its width originally 2R grew by exactly R per completed pair. Restore in the order of X145b, then reposition to p. This proves the charge even after arbitrary editing. Without the launch certificate one can use X145b on the left, paying for its first visits on that side separately. The path inequality and compilation complexity are unchanged because the two gap boundaries are polynomially bounded relative positions and the additional arrays use O(R) trits. Every one of the 36 scan rows, shifted halts and destination widths remains charged.

**The written [PI-148](../../proofs/seams147.md) bound.** Its P+R+3 certificate avoids the endpoint caution above, so use the original final motion. There is a further implementation detail for a certified lower bound rather than an exact position. Copying a whole left block at l can reach l−2R, beyond the guaranteed range even though all regular scans are in range. Use the charged restoring probes on that copy beyond the known extent, recording the true wall if encountered, and honor the resulting bound during restoration. This takes at most 2R probes plus block travel within the stated 50R. No uncharged probe during a regular outward excursion is required. Equivalently leave unnecessary out-of-range storage alone, since virtual cursors never pass −P−1. In the fallback version the ceiling of absolute left depth divided by R pays for each new negative block and may overcount by one. Both counted sides for the same tape cannot increment in the same update. The global balance suffices because two increments and an increase in D by at most 2R use at most the reserved 4R times 2000 beyond the old exit reserve. I pass the estimate with this reading of the probe budget.

## X147b · A single far excursion can separate the bounds

For sufficiently large unary k use h=24+9 ceil(log₂(2k)), N=15k+h as in D101. Use the k positive name-one units followed by one of the prescribed tags. Set Q=(N+2)², R=h, P=Q,

    d=floor((Q−4Nh−1)/4),   J=Q−1−4d.

One fully unrolled table of Q live states works for all these tags. On the first 2d steps both work heads advance d and return d with arbitrary prescribed writes, making the old contents nontrivial if desired. The input stays fixed. At this exact return trigger a trial with known wall zero. Make J updates alternating between zero and one, with a final stay at zero if J is odd. Then advance both d and return d with arbitrary rewrites. End the trial live at zero. In one final ordinary update emit one and accept. The original time equals Q and all displayed words are solved. The whole marked table is polynomial in k, with R logarithmic.

During the alternating part the virtual cursor stays zero until a work event or external action. The first work event requires logical displacement R. During the long advance and return each cursor first moves monotonically right and then monotonically left, so at most one completed pair occurs per tape. D=0. The regular count is ≤2d+2 by the path bound. Indeed each scored interval uses at most its travel in the long part plus one in absolute displacement, and the discount R−1 absorbs the one. Only the last uncovered action can score. The extra cost is O(R). Consequently the gain is at least J−2−O(R), exceeding 2h(N+2) eventually. The X145b peak charge alone would be at least 1000(d−R), exceeding Q on the same execution.

This is a gain for the stated layout on actual tagged successes with later raw resumption. It concerns the unguarded timing estimate. A policy demanding payment for every potential earlier stop might decline. The predetermined answer is easy and no requirement that a selector choose this family is asserted. The unproved step remains to force adequate gains on arbitrary actual challenges.

**Finite control.** Python 3 checks the two cuts, both seams and clipped slots on finite walks with arbitrary turns and edited trits. Some cursor moves are deliberately delayed. No proof of full compilation or the asymptotic claim is inferred. Expected X147 13158 329 311.

```python
def run():
    from itertools import product
    tests=clips=returns=0
    for R in (2,3):
        for w in range(-8,1):
            cases=list(product((-1,0,1),repeat=6))
            for direction in (-1,1):
                cases.append(tuple([direction]*9+[-direction]*18+[direction]*9)*4)
            for path in cases:
                W={i:(i*i+w+2*i)%3 for i in range(w,55)}
                V=W.copy()
                l,u=-R,R
                p=x=a=0
                C={i:W.get(i,0) for i in range(-R,R)}
                D={}
                for i in range(max(l,w),u):
                    V[i]=W.get(i-R if i<0 else i+R,0)
                def addr(i):
                    return i-R if i<l else i+R if i>=u else i
                def read(i):
                    return D.get(i,0) if addr(i)<w else V[addr(i)]
                def shift(d,val=None,grow=True):
                    nonlocal x,a,C,l,u,returns,clips
                    old=x
                    h=addr(x)
                    b=C.copy()
                    b[x-R if a==x+1 else x+R]=read(x)
                    if val is not None: b[p]=val
                    a=x+int(d>0)
                    data=b[x-R if d>0 else x+R]
                    if h<w:
                        D[x]=data
                        clips+=1
                    else:
                        V[h]=data
                    C={i:b[i] for i in range(a-R,a+R)}
                    x+=d
                    assert abs(max(w,addr(x))-max(w,h))<=R+1
                    if grow and old==u and x==u-1:
                        assert a==u
                        for i in range(u,u+R): V[i]=V[i+R]
                        u+=R
                        returns+=1
                    if grow and old==l-1 and x==l:
                        assert a==l
                        for i in range(max(l-R,w),l): V[i]=V.get(i-R,0)
                        l-=R
                        returns+=1
                for t,d in enumerate(path):
                    val=(W[p]+t+1)%3
                    assert C.get(p,read(x))==W[p]
                    W[p]=val
                    y=max(w,p+d)
                    shift((y>x)-(y<x) if t%3==2 or abs(y-x)==R else 0,val)
                    p=y
                    assert abs(p-x)<R
                while x!=0: shift((x<0)-(x>0),grow=False)
                if a!=0: shift(0,grow=False)
                for i in reversed(range(u)): V[i+R]=V[i]
                for i in range(max(l,w),0):
                    if i-R>=w: V[i-R]=V[i]
                V.update({i:v for i,v in C.items() if i>=w})
                assert V==W
                tests+=1
    print("X147",tests,clips,returns)
run()
```
