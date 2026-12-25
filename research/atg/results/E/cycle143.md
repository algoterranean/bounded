# E143 · Borrow on the first actual overflow

Cycle 143, E for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive Q, arbitrary satisfying outputs. Paper results. No priority or hardness assumption.

## E143a · Review of A139b,c

I pass [A139](../A/cycle139.md) with its delayed transfers. An erroneous eviction, stale frontier, shifted deadline or excessive table growth would refute the review.

* The previous epoch's second displacement is known at the start of the next one. Both the departing outer block and the received block are disjoint from the ongoing visit, even when the physical input service finishes last. A refill freezes that displacement. The two-epoch lag used for b_j,c_j is therefore correct.
* With radius 64, a first anchor mismatch of 10 blocks and a further 10-block epoch cannot reach the next refill's eviction zone. The first frontier is a physical header independent of the logical origin. Only an extension of that frontier needs extra space. A rightward slide by δ copies each trit with δ delay, preserving the unread suffix even for δ smaller than one auxiliary slot. End detection uses the original last slot and pivot. Reenter at the moved base by reverse strides. Virgin old payloads beyond the physical frontier are ignored at every extension after release. Mark and payload semantics need both rules.
* The displacement estimate counts the departing edge. Diameter ≤.7B gives at most .7B+1 scanned cells, and .4B displacement costs at most four shifted g-blocks. Legal input factors contribute at most poly(B)·2^(B/3) including alignment and walls. Since q≤2^(B/100), the count is strictly below 3^(.95B) for sufficiently large B. Header and direction charges and the final partial shift fit the stated allowance. The estimate may greatly exceed the original time.

## E143b · An auxiliary region only for unencodable evictions

Use either [G138](../G/cycle138.md)'s advancing rule or A139c's, with all A139b motion and rewrite freedoms. Set d=.7B or .95B respectively, r=B−d and w=2r+8<d. Supply any uniformly compiled dictionary of at most 3^d different B-trit words, possibly just the singleton blank word. Fix a positive counter cap polynomial in m+k. There is one uniform FP recompiler for every such choice. On each promised success of t steps with y emitted bits its bound is

    t − (B−d)u − Σ_full_return_i (B−max(I_i,P_{i−1},F_i))
      + y + 512 ceil(t/B) + 300B
      + 200 Σ_events (B+D+w(c+1)).

Use u′ for u in the .95 case. I_i and P are A139b's actual tour and incoming width. In cold epochs F_i is g times the absolute change of first cut needed to reach the actual first block at the epoch start, with g=B/10. In hot epochs F_i=0. Events are activations, refills and live releases defined below. D is the current distance in trits from the parked first cut to the auxiliary base (from the newly parked cut on activation). c is the greatest auxiliary cut in the current episode, zero at activation. No measurements are given to the machine. A missing trit, unsupported spill crossing or greater cost falsifies this bound.

**Cold service.** Use A139b's five-block and 64-block caches. Initially at return entry leave the first cut at the switch block. Do not seek the frontier. On a short primary crossing, try encoding the outgoing B trits in the supplied dictionary. Use the mode trit for initial advance code, later dictionary index, or literal split with a spill. Long slots stay raw. An outgoing short block without an index requires a spill. The outgoing block is in cache before the incoming service, so the decision requires only the class header. Inspect that end of the next primary slot with at most two extra updates, returning to the cut.

If no spill is needed in cold mode, first-work service shifts at most ten slots as in advance. Run it concurrently with the primary shift and input tour, at cost at most max(I_i,P_{i−1},F_i)+100 plus emissions. A short crossing in either direction needs no auxiliary service. No outstanding spill is allowed in cold mode.

**Hot service.** At the first needed spill park the first cut, retaining its at-most-ten-block lag. Go to the first slot beyond the greatest first cut. Install the auxiliary base and frontier there, initially coincident. Start signed coordinate l=0 at this actual primary cut. Every leftward short crossing increments l, every rightward short crossing decrements it, long crossings leave it fixed. Use physical auxiliary cut |l|. Keep only the sign in control, testing zero by the base flag. Crossing signed edge [a,a+1] exchanges the first half of slot a if a≥0, or the second half of slot −a−1 if a<0. Each half has r trits. Thus the two spatial directions share space without collisions even after reversing across the activating cut. The other half is preserved unchanged. On an incoming split read that half. On an outgoing split overwrite it after each trit is read. Initial or dictionary-coded incoming records ignore it. All incoming data are used only upon complete transfer. Inspect both class orientations as in A139. The frontier slot at first use ignores earlier episodes' payloads since neither half yet carries a live spill. Clear any stale header on extending the frontier.

During the shift update the count of outstanding split slots by outgoing minus incoming split indicators. On overflow remember permanently hot for this return. Until overflow, zero at the end of an epoch permits release before the next dispatch. Use A139b's refill before a hot epoch starting more than ten first blocks from its parked cut. The absolute auxiliary layout has exactly its base, pivot and frontier semantics, with the wider w. On release shift back to base, leave the region unaltered, return to the parked cut and recenter by at most twenty first slots. Resume cold with no first-cut lag. Release also at final live phase change regardless of count because second scans cease. At halt omit release. If zero and the next dispatch would reactivate, charge both events. Omit all terminal outgoing transfers of the abandoned second tape.

Each hot service overlaps input and primary plus folded auxiliary at cost ≤max(I_i,P_{i−1})+100 before emissions. Detecting the next class and zero and maintaining flags fit the constant since w<d. Activation, refill or release traverses fewer than twenty passes of each listed distance, including at most twenty first exchanges and a slide of at most 20(g+3) as in A139b. Charge these separately by the event sum. The startup, trailing slots, partial epochs and switched alignments fit A139b's ordinary non-event allowances. In particular no round trip by Δ is done on a cold return. All monitor changes, output chains and all 36 rows with true destination widths are compiled in polynomial size from O(B) symbols and a constant number of polynomial counters.

The comparison to Q(n) and guarded PB, FP and verified consequences are as in A139. The added index test, signed edge injection and outstanding-count induction are checks over explicit arrays in the [PI-89](../../proofs/induction65.md) argument. No rate of actual spills or transfer on unrestricted executions follows.

## E143c · A test with many refills but no overflow

Take positive strings of N/15 unit clauses on name one. In advance run input and work one together from the left sentinel to the right and back, one movement every four updates, advancing work two with blank writes throughout. Use a stationary visible update at the left sentinel to enter return. In return repeat the outward visible sweep at the same rate while work two moves left every step. Leave all work trits blank. Halt with the single bit one at the right sentinel. These successful traces have t=12(N+1)+O(1) and use a fixed finite control. Fix k and sufficiently large B for this table. The initial and terminal sentinel transitions use at most constant extra stays.

All but O(1) advance epochs count under the .7 rule. Every return eviction fits the singleton dictionary. Cold first service needs at most four first shifts per epoch, and all input tours have length ≤B/4+O(1). Thus E143b saves a positive fraction as N grows. A139b's refill sum alone is Ω(N²/B), since in the first half of the return there are Ω(N/B) refills and the advance first frontier is still Ω(N) sites beyond each parked cut. This separates the estimates on actual successful paths. It does not give a near-deadline solver. Next test whether sparse persistent spills can avoid activation when first travel is long.

Python 3 checks the signed pairing and rate margins. Expected E143 2048.

```python
from itertools import product
count=0
for seq in product((-1,1),repeat=8):
    z=0
    a={}
    for t,s in enumerate(seq):
        nxt=z+s
        raw=min(z,nxt)
        key=(max(abs(z),abs(nxt))-1,raw<0)
        assert key==(raw if raw>=0 else -raw-1,raw<0)
        a[raw]=key
        assert len(set(a.values()))==len(a)
        z=nxt
        count+=1
for B in (10000,20000):
    for d in (7*B//10,19*B//20):
        assert 2*(B-d)+8<d
assert 2**344<3**220
print("E143",count)
```
