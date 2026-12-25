# G138 · Compress only the local stretches, and repay all borrowed cells

Cycle 138. G for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), inclusive Q, arbitrary satisfying assignment. Proposed mathematical results. Compare [PI-124](../../proofs/overlap109.md), [PI-141](../../proofs/restore130.md), [PI-139](../../proofs/context126.md), [G127a](cycle127.md), [A134d](../A/cycle134.md) and [G136c](cycle136.md). No priority assertion. The key difference from fixed visible dictionaries is to preserve a variable-length representation on the advancing tape even through unrestricted rewriting on its return. We never store a joint visible record.

## G138a · Mixed fast and local epochs with all ternary data

Fix a sufficiently large B divisible by ten satisfying B≥10000, B≥100 bitlength(m+k+2) and B=O(bitlength(m+k+2)), m full marked length, k≥1 unary. Use a supplied state partition with these conditions on successes.

* In advance head two starts at zero and advances onto fresh blanks on every continuing row including entry to return. The input and first work head can move independently, and all work trits may be edited arbitrarily.
* During return, at every scan including the exit, work one remains within B sites of its switch position. The input stays fixed up to the exit action. Tape two has **unrestricted** movement, rewrites, revisits and use of its origin. Both tapes can affect the output.
* Final ignores second scans entirely, with unrestricted first and input behavior. Any phase can end early, including by halting. Empty phases are allowed, with one occurrence each.

Use B-update epochs separately in each phase, last possibly partial. Let Δ be the largest first-head coordinate in advance including its endpoint minus the coordinate at that endpoint. Put Δ=0 when no return is used. Let u count full advancing epochs i≥2 where both input and work one in epoch i−1 scan intervals of size ≤B/3 each and the PI-124 input tour in i has length ≤.7B. For every such e and parameters there is one polynomial compiler preserving every promised t-step success and its y-bit answer within

    t − .3B u + y + 128 ceil(t/B) + 20Δ + 100B.

A false reentry, surviving scratch trit, missed deadline under the displayed budget or superpolynomial marked size refutes this result. There is no per-input advice, syntactic first-work restriction or membership test on the stored arrays.

**Advancing.** Use the PI-124 first-work moving window with g=B/10 trits per block, radius 32 blocks, adding three trits per slot for origin, frontier and parking flags. The physical cursor starts epoch i at the block of the first-head position at start of i−1. Transfer it to the block at start of i, initially no transfer. There are at most ten shifts. All logical scans of i are in the common interior. As usual, below cut a physical slot j stores logical j−32, at or above a it stores j+33. Origin identifies virtual clipping and all ordinary untouched slots are blank. Keep a unique frontier flag at the start of the greatest cut reached, initially zero. On going farther erase the previous flag and install it at the latest cut, maintaining the flag even on intermediate stops of a multi-slot transfer. On retreat never erase it. A header can be checked on arrival with one extra stay per slot and preserved on an exchange. Thus service costs ≤(g+5) times the shift count plus 3. The PI-124 tour requires at most its length plus one update using first-visit dispatches. On an early phase switch the final input position is included. Since a previous local span bounds first displacement by B/3 including departure, at most four shifts are needed in the counted epochs.

During epoch i deposit the preceding full B-block of second writes. Each primary slot has data width B or d=.7B, with four trits in addition for class at both ends, origin and mode. The short class is used for the two small scanned spans of the theorem. Their initial state, input symbols and old first-work trits, offsets and wall flags determine the entire write sequence, since second scans are blank. There are at most q poly(B) 6^(B/3) such descriptions for q live states, well below 3^d. Enumerate and index exactly. The first-work snapshots can be taken from the cache at epoch start. Retain all input observations and the starting state until the end of the epoch, then choose the class and label. Long data are literal. No second dictionary is needed.

Pay for three dummy long slots before the first advancing deposit. Each service runs concurrently, holding idle heads and preserving every trit. Control unrolls all rows possible with observed input, exactly as in PI-124. Hold outputs for delivery at one update per bit, including the final bit upon halt. It follows that an ordinary full advance epoch costs ≤B+64 plus its emissions, and a counted one ≤.7B+64 plus its emissions. For an incomplete epoch or a last full block pending at a live phase switch allow another 3B to finish deposits in order. Hold the final partial second block raw and pad with blanks. In final use the same first and input services with no second deposits.

**Return preparation.** Bring the first physical cut to the actual switch block, at most ten more shifts. Save this parked slot by its dedicated flag. Walk in slot increments to the frontier, then one slot beyond, to a base in untouched blanks. Both this walk and its reverse together cost ≤20Δ+10B since all prior cuts were attained first-head blocks. The cached first band handles every continuing return write and scan. Any movement on the exit can be processed there before resuming the first-work service.

If h full second blocks were deposited the second head is logically in block h. Read backwards and erase the last three physical slots, using the dummy slots as needed. Observe the class from the trailing trit. This brings the physical cut to slot h, with slots j<h holding logical j−3, j≥h blank for logical j+4. Cache the radius-three window, including the padded current block and untouched blocks to the right. Flag block zero at its initial deposit or in the padded block if h=0. Dummy blocks carry no origin. Thus every short slot lies strictly left of the initial cut.

**Arbitrary rewrites.** Freeze each physical slot's width forever. A blank slot has long class, raw mode and no origin. Primary exchanges are those of PI-141, one shift at most per B updates including a possible last partial epoch. At every exchange read the incoming block and write the outgoing one raw. All edits occur within the common interior. A long slot simply holds all B trits. An original short slot is decoded once from its short payload in initial mode. On every eviction into a short slot store the first d trits in primary storage, use raw mode and place the remaining r=B−d in its own auxiliary slot.

Pair short slots in descending order with auxiliary slots of r+2 trits from the first tape's temporary base ascending. At primary cut a the auxiliary cut b counts short slots at indices ≥a. It starts at zero. Thus a leftward short crossing exchanges auxiliary slot b while advancing, a rightward one exchanges slot b−1 while retreating. Ignore incoming auxiliary data when the primary mode was initial. No long crossing moves this auxiliary cursor. Only the order matters. No numerical b or a is stored.

Each auxiliary slot has base and frontier flags. Mark the base and maintain the furthest auxiliary cut c like the first frontier. For either direction inspect primary class first by its end trit, then exchange both payloads concurrently, moving left before a decreasing exchange and staying on the last write of that exchange, arriving at the new cuts. The incoming mode and origin are needed only upon completion. The outgoing block is known before dispatch. Including end flags, orientation, auxiliary frontier changes and dispatch, each shift costs at most its primary data width plus 32 updates, since r+2<d. A no-shift epoch uses one dispatch. Output is charged separately. A live exit need not perform any terminal shift on the discarded tape.

**Paying to clear everything.** If s short shifts were executed then

    2c−b ≤ s.

Indeed reaching c took at least c such shifts and reaching b afterwards needed at least c−b. On release walk from b up to the frontier c, then erase backwards to the base, including both flags. This costs ≤(2c−b)(r+2)+6 by aligned header scans on the outward trip, then a backward clearing pass reading each header before erasing it. All temporary storage is again blank, including abandoned auxiliary records even if b=0. Rewind to the parked first slot and clear its mark. The saved r per short shift pays the r part of the clearing cost. The remaining two per short shift fit the return epoch allowance. This payment works for every stopping time. If halting, the release may instead be omitted.

Full epochs thus fit B+64, minus .3B on counted advance epochs, plus all emitted bits. Rounding three terminal fragments costs at most 3(B+64). Initial and discarded slots, switch transfers, frontier and parked marks, partial deposits, resumption and the first rewind fit 20Δ+90B in total, giving the stated inequality. All arrays use O(B) trits. The full finite dispatches, all 36 rows per state, destination widths and shifted halts have polynomial cost.

## G138b · Transfer and dense preparation

Apply [A99a](../A/cycle99.md) outside this compiler and [D94d](../D/cycle94.md) on a logarithmic short cutoff. With N=n+h, h the tag width, PB yields a polynomial batch or a genuine successful tagged run violating a phase condition or

    Q(N)−t+.3B u ≥ y+128 ceil(t/B)+20Δ+100B+2h(n+2)+h².

FP selection generates the alternative. Verified use needs verified guards and array induction on the finite crossing counts and slot invariants as in [PI-89](../../proofs/induction65.md). No general bound on u is proved.

In [G136c](cycle136.md) take its B=10^6 L exactly. Each full preparation epoch visits at most two neighboring regions on the visible heads, with spans ≤288L+2. Its actual travel is ≤(40·37·2·144+1000)L by its stated row construction, with the remaining time in stays. Thus every row epoch except the first counts. The compiler saves a positive fraction during the preparation of arrays saturating the isolated rank-18 joint slots. This argument permits every sequence of fresh second writes on these geometries. No charge is repeated for the entropy of a later use. Fast sweeps with no counted epochs remain an obstruction. The next target is removing the per-epoch overhead when u is sparse.

**Reproduction.** Python 3 checks every five-slot class pattern and nine-step walk with clipped left wall, as well as two elementary margins. No simulation of the full compiler is claimed.

```python
from itertools import product
n=0
for types in product((0,1),repeat=5):
    for moves in product((-1,1),repeat=9):
        x=5
        b=c=s=0
        for dr in moves:
            y=max(0,x+dr)
            j=min(x,y)
            if x!=y and j<5 and types[j]:
                b-=dr
                c=max(c,b)
                s+=1
            x=y
            assert b==sum(types[x:]) and 2*c-b<=s
            n+=1
assert 6**10 < 3**17
assert 40*37*2*144+1000 < 700000
print("G138",n)
```

Expected G138 147456.
