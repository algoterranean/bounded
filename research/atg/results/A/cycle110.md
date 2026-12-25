# A110 · Switching freely between two copies of the input

A, Cycle 110. Independent review and proposed strengthening for PI and E. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary marked [v1](../Z/cycle32.md), any answer, inclusive Q. External mathematical arguments unless indicated.

## A110a · Review of E109 and R109

I pass [E109](../E/cycle109.md) and [R109](../R/cycle109.md) under their stated restrictions. I also checked the [PI-124](../../proofs/overlap109.md) windows on which E109 depends.

* Every data token has at most three possible successors. The alignment at the left sentinel is fixed. The binary-prefix work count is bounded by summing 2^i through g, including the all-blank option. The displayed code inequality has strict slack. A write at the current work head before any movement ensures no skipped cell when the head reaches a new site. Mark and preserve the physical zero slot on a used tape independently of the logical origin flags. A shift left reads the preceding slot in reverse and completes it with a stay. The final transfer is unnecessary since all current logical scans access the intersection of the old and new windows. The skew for A increases its old distance from 2w to at most 3w. Buffering even a final simultaneous emission costs at most y plus dispatch and finish. The construction is polynomial despite enormous constants.
* R109 can determine each decision with the physical cursor at the required virtual position, since a deleted chunk leaves that position unchanged. The original suffix begins at physical H+1, including the possible sentinel. After the counter expires a leftward divergence is possible on reentry to the modified prefix, so dropping that escape would be invalid. If final credit ≥B all short repeat candidates were eligible in sequence. The number of possible short clauses is fixed, and short distinct literals per retained clause are bounded by 2A. Counts can use integer A,B with the stated strict margins. Under the fixed-size rule no residual positive credit smaller than s occurs. These arguments would fail with a missed required bit before a long return, a collision of tags, or a contrary deletion count.

## A110b · A pointwise distance promise suffices

Keep E109b's fixed c≥1 and g,w,B,P, its two binary-prefix eviction conditions and its time bound. Replace the designated close head assumption by

    min(|x−u|,|x−v|) ≤ B at every logical scan,

where x,u,v are input and work positions respectively. Here eviction refers to the work-centered windows below. In particular binary writes suffice. No indicator of which work head is close is supplied. For every e and unary k the uniform polynomial compiler gives the same output and verdict in ≤12(N+2)+0.99t+y+2 updates on all such halting traces. An overrun, inaccurate handoff, new scan symbol, or superpolynomial code would falsify this result.

**Duplicate the immutable component.** Run E109b initialization identically and simultaneously on both work tapes, using the same input and combining the corresponding work block with its own copy of the input at matching absolute positions. Both initial works are blank. The slot count and first-slot flags are synchronized. The input track is immutable in every record, including at later evictions, while payloads of the works may differ. Its padding beyond the right sentinel costs nothing on the infinite initially blank tails. This is still the same fixed alphabet and the same 12(N+2) budget.

**Center each cache on its work head.** Apply PI-124 with B-step epochs, radius 3w blocks of g logical cells on both tapes. All work reads are within 2w of their respective old centers and w of the new. At every single logical scan, a close head provides the needed input record in its own cache, since a distance of at most B=gw adds at most w blocks to these inequalities. No marker for the arrival of the other head is needed.

**How to choose the copy.** Keep both signed differences u−x and v−x modulo 2B+1. Also retain one certified close head. Start on the first work head at distance zero. In a step the true movement of each work head is available by its own origin flag and offset, and input motion by the known sentinel symbol. Update both residues accordingly. For the certified head the old exact difference is the unique representative in [−B,B]. Apply the two actual movements to this exact difference **before** reducing. If it stays in range keep the head. Otherwise the other head must be close at the next scan. Switch to that head and take the unique bounded representative of its updated residue.

The induction uses no information from beyond that next scan. A halt needs no further choice. Merely comparing residues to determine closeness would be invalid because a distant head can have the same residue. For example if x=0 and u=2B+1 the representative of u−x is zero. The previous certified head and the pointwise promise resolve this ambiguity. Both work heads may leave the input neighborhood for unboundedly long disjoint periods.

The extra control factor is at most 2(2B+1)² besides a constant number of additional O(B) data arrays. Each dispatch still requires at most B simulated steps in the compiler. Exchanges still take Pw+3 updates at most per nonterminal epoch, before charging y separately. All row widths and polynomial construction bounds follow from E109b. No concurrent control over two physical heads on a single tape was assumed.

**Transfer.** [E109c](../E/cycle109.md) now applies with this pointwise promise. An FP refuter at Q yields, for every valid e and positive unary k, k distinct positive tagged words with assignments through one common polynomial horizon in marked size plus k. Each is a genuine Q-miss or a success violating the pointwise promise or the eviction test. Under PB at Q one gets the existential result. The same blacklist, short exclusions and A99 suffix apply outside the new compiler, so the longer execution receives exactly its own inclusive cutoff. No internal verification premise is inferred. The new case includes repeated full sweeps with the input carried alternately by each head, even without knowing the intended handoff schedule. Arbitrary ternary evictions and independent excursions of the input from both heads remain open.

## A110c · Review of PI-125

I pass [PI-125](../../proofs/unit110.md), including the work-wall test and the exact maximum. A wrong test, extra service cost or use of an unrepresented coordinate would overturn the audit.

1. On the first move save S. Read the adjacent T on the second and step back. The third writes A≠T and moves left. The fourth preserves the current value and moves right. When x>0 the fifth scans A, so replace by S and stay. When x=0 it scans T, so preserve it, step left, and restore S on the sixth. The protocol preserves the neighboring values even if they equal S. Choosing A based on T is indispensable to this argument.
2. For increasing transport x→x′ the exchanged coordinates are [a,x′). For decreasing transport they are [x′+1,a). Both are exactly the scanned coordinates that change sides. In particular if the distance is one and the cut already correct there is no exchange, just one movement. The overlap margin covers either orientation and the pending writes. The clipped physical motion during a restoring probe never affects a logical displacement.
3. Distinct probed multiples require travel ≥M−2B. A repeated one after discarding requires a trip beyond M/2 and back to ≤2B, giving ≥M−4B. The first record at zero is legitimate without probing. For the input, the last first-visit read consumes one update but its first return move can coincide with it. Hence max(Lᵢ,Aᵢ+1) suffices, even with a final unscanned destination. In a partial last epoch the incoming transfers from the previous one may still be longer and are accounted for.

## A110d · Probe only during transport

In (2) of PI-125 one may replace the entire probe charge by

    6 floor(2t/M)

for the same parameters and the same logical displacements. The level of the absolute movement bound is unchanged. This is an external strengthening, with no claim that the residual term is always within the time budget. A wrong restoration, inaccessible scan, superpolynomial charge or overrun would refute it.

Let z be the logical work coordinate one epoch behind. Instead of x=z use the shifted physical coordinate x=max(0,z−2B). Use PI-125's two cut orientations with radius 5B+2. Keep the offset z−x, an integer in [0,2B]. Write Δ for the signed change of z, known at dispatch. The intended movement is

    x′−x = max(−x, (z−x)+Δ−2B).

Its size never exceeds |Δ| by the Lipschitz property of truncation. The transfer of slots is the same monotone operation with actual destination x′. At dispatch, z is known exactly when x=0. Otherwise z>2B and the current epoch, even counting its predecessor, requires no wall decision. Every access lies within 4B of x and 3B of x′, so the enlarged common interval suffices. Initialization still uses all blanks.

**Implement the truncation.** Move the requested signed amount (z−x)+Δ−2B, stopping a leftward move at the physical origin. Recompute the offset by adding Δ and subtracting the actual signed movement. Detect origin at every reached position congruent to zero modulo M, including the endpoint, using the six-step restoring probe when no current record applies. The initial record is zero. If already at the origin and asked to move left, make no movement or cut change. A transfer started toward the left performs the same exchanges regardless of its stopping point, since each is determined by the direction, old cut and currently scanned coordinate. The so-far undisclosed endpoint itself has no exchange. In particular no clipped physical left step is even attempted. The origin indication at this endpoint is known before the next dispatch.

Maintain a signed distance to the most recently identified multiple within M/2, evicting it when exceeded. Test arrivals at distinct multiples are at least M physical movements apart. Two tests at the same multiple require leaving this radius and returning, again costing at least M. The initial record pays for the first separation. The bound follows by charging monotone travel at most t per tape. When probing, freeze all ordinary services at the arrival, probe and restore. Serialize two probes if simultaneous. Each probe starts on the very next update and ends on its last restoration, retaining the independent service counters. Resume the ordinary schedule immediately. If an arrival is the last service event and another epoch follows, complete bookkeeping on the last probe update. At a final halt one may omit unneeded endpoint detection. Thus outside these intervals the maximum in PI-125 still suffices and no extra update is charged. All new controller factors are polynomial or 2^O(B), including offsets for partial transfers.

The clock application through the A99 wrapper carries over directly, with this smaller charge. Increasing M by a further polynomial factor in PI-125 can absorb its original per-probe factor asymptotically. The concrete improvement here holds without that increase. High full-speed monotone displacement remains a barrier for this estimate.

Compare [A108](cycle108.md), PI-124 and E109. The parent fixed-clock note §4 and [Ben-Amram, Christensen and Simonsen, §4](https://cjtcs.cs.uchicago.edu/articles/2012/7/cj12-07.pdf#page=20) concern other targets or fixed-resource limitations. No priority or unrestricted speedup claim. Next seek to overlap origin detection with unrelated services and recover cases of input travel far from both work heads.

### Finite control

Python 3 checks residue handoff, displacement and exchanged intervals only. Expected `A110 15688`.

```python
from itertools import product
checks=0
for B in range(1,5):
    m=2*B+1
    for a in range(-B,B+1):
        for b in range(-4*B,4*B+1):
            for i,j,h in product((-1,0,1),repeat=3):
                p,q=a+i-h,b+j-h
                if min(abs(p),abs(q))>B:
                    continue
                chosen=p if abs(p)<=B else (q+B)%m-B
                assert chosen==(p if abs(p)<=B else q)
                checks+=1
    for z in range(10*B):
        x=max(0,z-2*B)
        for change in range(-min(z,B),B+1):
            y=max(0,z+change-2*B)
            assert y-x==max(-x,z-x+change-2*B)
            assert abs(y-x)<=abs(change)
            for a in (x,x+1):
                route=range(x,y,1 if x<=y else -1)
                swaps={j for j in route if (j>=a if x<y else j<a)}
                end=y if x<y else y+1 if x>y else a
                assert swaps==set(range(min(a,end),max(a,end)))
                checks+=1
print("A110",checks)
```
