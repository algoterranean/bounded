# A159 · Check the two recoveries and encode only at eviction

A, Cycle 159. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), any satisfying answer at or before the last update. Mathematical arguments, no separation assumption and no priority claim.

## A159a · Independent audit of [E158b](../E/cycle158.md)

I pass the stated trace guarantee. On a rising crossing from p to p+1 the outgoing trit is U[p−R] and the incoming one U[p+R]. The first time V crosses a previously unknown edge its old coordinate is the greatest so far. Hence p is maximal so far, and p+R was never written, including on departure. Returning to an old edge uses the stored value. On descending a jump the old cache starts at p−R and ends at p+R−1. This last value goes to the edge as the new leading one arrives. If the origin flag is sent out it travels on exactly one edge and moves back on that same edge. The U scan and any actual wall clip are determined by the signed offset. Positioning that flag among 240 sites plus absence is covered by the second 241 factor. The record inequality holds even with arbitrary edits preserving the V alphabet.

At a left record boundary V may need its preceding edge. Its farthest encoded trit is at distance 210 from the cursor at that boundary. Across a dispatch the cursor moves at most 21, so all necessary trits stay internal under either cut orientation. First right scan completion uses the real sentinel. In the delayed tag case that means the **virtual** right sentinel, serving the finite tag before then. A 24-step test which fails must discard its imagined edits and execute just the first step under the same table lookup. These checks include a simultaneous emission and halt. A missing flag, a group shorter than announced, or a failed scan on an eligible execution would falsify this review. The promises are necessary to the argument even on short words where success is required.

## A159b · Independent audit of [PI-151](../../proofs/escrow156.md)

I pass the sufficient coverage and unlisted success claims. Prepare the sublist only from scans actually reached through Q. On another word a matching descriptor record need not give a solution. It agrees on the already printed string, and the entire guessed answer is tested before replacement. At the first scan the B-bit band is known even after backtracking, since arrival from outside that band crosses every intervening position. The departure from x in validation is parsed once. If x=0 the symbol to consume first is the sentinel. Advancing to the opposite sentinel leaves the final bit already consumed and permits acceptance or a first emission on the very next scan there.

Let l be the withheld count, g the actual sum of skipped updates and p,x distances from the right. At startup the new distance is at most max(0,|x−p|+s−1) for a block of s steps. At activation x≤B, so x+p≤2B. Afterward x increases at most by further gains and p never exceeds B. Both the input recovery and l emissions can take place in max(movement,l) updates without disturbing work. A stop before an unexecuted block needs the intact old scans, which the speculative lookup leaves untouched. At substitution d≤l+max(1,v−printed−l) implies the stated success guarantee, including zero remaining bits. A wrong off-list answer taken without verification or a single unpaid final step would refute the proof. The guard still needs the actual coverage test or yields an escape.

## A159c · Joint records only at eviction

For any valid e choose B as in E158b. Put L a sufficiently large multiple of 6000 of order bitlength(m+k+2), d=49L/50. Use the same first-crossing construction with either the original ten-jump quota or no quota, fixed at compilation. Require |u−f(v)|≤B throughout. Allow arbitrary ternary edits on both work surfaces. Partition V and its outgoing edges in groups of L. A record contains the V values, discovered and jump bits for each edge, the carried U trits with origin flags and the V origin flag. This is O(L) trits regardless of the number of jumps.

In addition to the E158b inner U cache, keep in control the current V record and its two neighbors uncompressed, ignoring negative records. Update this window **at every logical step**. At a crossing between records on V first do the E158b jump or nonjump and all edits. Encode the record leaving the three-record window and decode the newly entering one. The current and previous edge are always covered. The ordinary unknown blank record uses a reserved all-blank code. For nonblank evictions use any [PI-144](../../proofs/learn135.md) family of at most 3^(CL) enumerable sets of at most 3^(.975L) records each. Assume the actual nonblank evictions belong to some one such set. No family member is supplied on the run. PI-144 spends at most .98L trits per eviction including the version field and room for the separate blank code for sufficiently large L. Earlier versions remain readable. Encodings left behind for records in control are stale until overwritten on eviction.

Under these assumptions an FP compiler spends t−Σ floor(l_j/50) steps, with stretches as in E158b. Use one physical surface for the encoded V records, the other for input as in A152b with L-bit blocks, including both sentinels and unknowns. The latter fit d trits since poly(L)·2^L < 3^d eventually. Both use encoded coordinate floor(49w/50) and outer cut radius 4L. Origin flags and offsets modulo L suffice. Initially the three active V records and the origin on each surface are in control. All exterior trits are blank. A touched block at a dispatch lies at most two block indices from the current index at a logical step. Its encoded trits are within 3d+49 of the initial physical cursor and remain internal throughout transport since 3d+98<4L. All accesses and evictions including repeated backtracking can therefore be computed from the snapshot. Only the final encoded edits must persist there. Dispatch 50 silent nonhalting rows after loading at the first right scan, or a singleton otherwise, exactly as in E158b. Each 50-group has absolute net motion ≤49 on each encoded tape, costing 49 actual concurrent updates with idle padding. Every singleton needs one. There is no additional physical service for keeping the three active records in control.

The original capped E158b family can be included by one additional set. A length-L record splits into L/240 records of the audited type, hence the set has at most 3^(.875L) members. This retains applicability with a smaller gain per step. Even trit histories outside every set are allowed between evictions. The outer windows, live records, versions, exceptions and jump cache use O(L+B) trits plus polynomial state factors. All 36 scan rows and both shifted halts with exact destination widths are filled in polynomial time. Invalid code or exhausted list branches can reject outside the promise. An unseen edge on an eligible trajectory or any loss in the exact time bound would refute this conditional result. Apply D101a only with the short and tagged success guarantees and adequate timing. The challenge remains to pay for an unexpected incompressible eviction without sacrificing later access.

**Finite control.** Python 3 gives A159 604725. This checks the small-record capacity and a sample transport geometry. It cannot certify the simulation.

```python
from math import comb
assert 2*241**2*2**240*sum(comb(240,j)*3**j for j in range(11)) < 3**210
n=0
for w in range(6000):
 for j in range(-50,51):
  if w+j>=0:
   x=49*w//50
   y=49*(w+j)//50
   assert abs(x-y)<=49
   for u in range(max(0,w//6000-2),w//6000+3):
    assert max(abs(5880*u-x),abs(5880*u+5879-x))+49<24000
   n+=1
print("A159",n)
```
