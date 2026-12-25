# A139 · Moving both visible heads through a mixed-slot return

Cycle 139, A for G and PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive Q, exact output including acceptance on emission. Paper results. No hardness assumption for the compilers or priority assertion. Compare [PI-124](../../proofs/overlap109.md), [PI-141](../../proofs/restore130.md), [E132](../E/cycle132.md) and [G138](../G/cycle138.md).

## A139a · Independent audit of G138

I pass G138 under its phase conditions. A width mismatch, damaged spill, false high-water flag, late emission or excess charge would falsify this audit.

* During a continued advancing epoch, consecutive observed input and work intervals each have at most B/3 sites in the qualifying case. A final departing movement adds at most one to the scanned diameter, hence at most four aligned g-block shifts are needed in the following epoch. The combined count q poly(B) 6^(B/3) has exponent below .56B in base three at the given scale. The PI-124 service for the following input tour reads every required bit even when a move to a previously read endpoint ends that epoch.
* The frontier and parking flags belong to physical first slots. The origin belongs to the logical record and moves with it. At the furthest cut the right-facing physical slot is untouched except for flags. Inspection of the arriving frontier field takes at most one extra stay. Its prior value and the outgoing direction suffice to propagate the mark.
* Three deleted trailing primary slots leave the cut at h irrespective of payload widths. For h<3 some deleted slots are negative-index dummies. A short primary crossing always exchanges the auxiliary slot of the same ordinal measured from the high end, even if intervening long slots were changed. A virgin class needs no initial auxiliary value. Decode only after both transfers. The new mode and outgoing origin are already known. No missing rightward-move scan is needed for a leftward operation, which starts by stepping onto the trailing header.
* Reaching c and ending at b requires at least 2c−b short shifts. Clearing the whole borrowed area therefore fits G138's claimed saving on the short crossings. The upper bound on the [G136c](../G/cycle136.md) schedule is (40·37·288+1000)L < .43B. The span and clock conclusions use the stated padding and the fact that the visible heads never need to leave the two neighboring regions.

## A139b · Charge first-tape refills and discard the auxiliary region lazily

Take every G138 program and parameters, **remove both restrictions on the visible heads in return**, allow every rewrite and any exit, and keep advance and final as there. There is a uniform polynomial compiler. It preserves all such t-step successes with y output bits. Here is a bound computed on the original history. Use B-epochs in each phase, allowing a short last epoch.

* In return maintain an anchor at the current first-work block (width g=B/10) initially. Before an epoch, if the first-head block is more than 10 blocks away, recenter at that block, one refill. The anchor changes by at most 20 blocks per refill.
* Let I_i be the PI-124 input tour length in return epoch i. Let P_i be 0 for no primary shift, d=.7B for a short shift and B for a long shift. Use the actual second-head endpoint blocks. Set P_0=0. In the **last** epoch no outgoing shift will be needed. Let b be the number of short slots at or above the cut after all previous shifts. Write r=B−d. For each refill j let b_j,c_j be the auxiliary cut and maximum cut after the shifts through two epochs before the new epoch. Let D_j be the physical distance in trits from the old parked anchor to the auxiliary base.
* Use G138's u and Δ. If there is no return set b=0. Let D_end be the distance from the last parked anchor to the auxiliary base for a live exit, zero otherwise. Then time is at most

      t − .3B u − Σ_full_return_i (B−max(I_i,P_{i−1}))
        + y + 256 ceil(t/B) + 20Δ + 200B + 2 D_end + (r+4)b
        + 100 Σ_refill_j (B + D_j + (r+4)(c_j+1)).

A wrong position after refill or exit, corrupted first tape on later reuse or violated cost bound refutes the assertion. The measurements are not supplied as advice.

**Service during return.** Preserve G138's width layout. Enlarge the first window radius to 64 and the second to 5, with five initial dummies and five trailing slots removed instead of three. In return the first window covers all scans and rewrites until the next refill since the block is within 10 at start and moves at most another 10. Delay each primary shift and any paired auxiliary shift to run in the *next* epoch, concurrently with the input tour. Both tapes in those exchanges are physically available. The primary scans in the current epoch are within two blocks of the old center and one of the arriving center. The entire previous eviction is disjoint. A no-shift dispatch costs one update. Otherwise G138 takes the primary width plus a fixed number of updates for headers, end alignment and flags. Allow r+4 trits for each auxiliary slot, including two more flags. Thus max(I_i,P_{i−1})+64 plus emitted bits suffices. On a live exit finish the incoming transfer. The terminal outgoing transfer can be dropped. A pending shift is held through any refill.

**Refill.** The auxiliary base is the start of the first slot strictly past the greatest first cut. This invariant concerns physical space. Put an extra mark at auxiliary cut b_j and rewind to base by slot headers. Record in control the required signed shift of the parked first cut. Walk left in first-slot strides to the parked mark. Determine whether the new anchor will pass the first frontier by inspecting at most 20 first-slot headers to the right, stopping on finding the frontier. If it will, let δ≤20(g+3) be the required extension in trits.

Before entering the new slots, slide the entire auxiliary region through slot c_j inclusive right by δ. From the frontier walk one slot to the auxiliary base. Stream trits right with a δ-trit delay line, depositing blanks for the first δ cells. Read every old trit before overwriting it, stop feeding on the last trit of the flagged frontier slot and finish the queue. The base and pivot marks move too. To return, read the aligned slots backward to the moved base. Take δ additional left steps to the old base, then return to the parked first slot. If δ=0 omit the slide. The newly released first slots are pristine. Perform the at most 20 normal first exchanges installing updated cache data, moving the first frontier when required and moving the parked mark. Walk in slot strides to the new auxiliary base and then up to the pivot, clearing just that extra mark. The parked and active auxiliary layouts are restored.

All header strides have compile-time widths. The refill makes fewer than 20 passes over any one of the distances D_j+20(g+3), (r+4)(c_j+1)+20(g+3), plus the at most 20 exchanges and fixed dispatches. The stated 100-fold allowance covers these as separate sums. No position or refill count needs an absolute register.

**Release.** For a live exit simply rewind b auxiliary slots to the base. Leave every auxiliary trit in place. Move back to the parked first slot, remove the parked mark and resume the ordinary first service, recentering by at most 20 shifts. On every first rightward exchange from the physical frontier into a new slot, the new slot is still logically untouched. Ignore any apparent marks and any old data there. Treat it as a virgin blank slot and install the new frontier at its header, resetting all unrelated flags. Preserve the virgin status for the payload until a full exchange from this slot. At a leftward retreat the frontier stays in place. A future crossing toward the right from a position strictly behind the frontier encounters initialized slots, with the sole virgin slot being the frontier itself. This is exactly the semantics of an initially blank suffix. It is valid because the second tape is released permanently. It would be unsound in a model requiring physical erasure.

Startup, partial slots, recentering on exit, dummy changes and the three short terminal epochs fit the extra 100B beyond G138's allowance. The original trip to the first frontier costs at most 20Δ+10B. Arrays, queue and caches occupy O(B) symbols, with polynomially many control combinations. All rows, destination widths including both halts, simulated first visits, emission chains and monitor updates have polynomial construction cost. No operation is deferred beyond acceptance.

With fixed input, each full short shift saves r before rewind. Thus at most the **net** auxiliary distance is charged back, even if many visited slots were later abandoned. With moving input, the maximum charges competition for the same updates explicitly. Arbitrary first motion can make the refill charge large. This is a time inequality on actual traces.

## A139c · Shortening from endpoint displacement alone

In A139b one may instead take d=.95B for B sufficiently large and divisible by 20. Use short primary records for every full advancing epoch whose absolute first-work displacement is ≤.4B, regardless of the input scans. Replace .3B u by .05B u′, where u′ counts full advancing epochs after such a block having current input tour ≤.95B. Update all short widths and r accordingly. A record missing from the dictionary or a late dispatch would refute the conclusion.

Indeed a walk with displacement D visiting an interval of diameter H takes at least 2H−D moves, by considering its first visits to the two extremes in either order. Hence the earlier work scans have diameter at most .7B. The old trits there together with starting state, offsets, wall flags and the input factor determine all advancing writes. By [X127b](../X/cycle127.md), legal B-bit input factors including delimiters and short intervals have at most poly(B) 2^(B/3) choices. Total list size is bounded by

    q poly(B) 3^(.7B+1) 2^(B/3) < 3^(.95B).

The inequality uses q≤2^(B/100) and 2^(.344)<3^(.22). The advancing first transfer now takes at most four shifts, well within the longer short epoch. All records are chosen only at completion of the source epoch. Unlimited later edits and the two exposed motion costs from A139b still apply.

**Transfer for both versions.** Compare the entire upper bound with Q(n) on each relevant successful tagged run of length N=n+h. Compose [A99a](cycle99.md) outside the compiler and apply [D94d](../D/cycle94.md) at logarithmic cutoff. PB yields a batch through one polynomial horizon or an actual tagged success escaping the stated hypotheses or time test. FP selection generates that alternative. For T-verified generation verify the cache, mark and delay-line recurrences by induction on supplied finite arrays with [PI-89](../../proofs/induction65.md) conservation. Unconditional transfer for a class still requires the corresponding trace bounds. The next challenge is covering the refill costs even when both work heads simultaneously travel far from all cached data. No unrestricted PB implication follows.

**Finite checks.** Python 3 tests every small signed walk and every indicated shift of a marked auxiliary region. These tests do not simulate the compiler.

```python
from itertools import product
walks=slides=0
for p in product((-1,0,1),repeat=8):
    x=[0]
    for i in p:
        x.append(x[-1]+i)
    assert 2*(max(x)-min(x))<=8+abs(x[-1])
    walks+=1
for n in range(1,16):
    for delta in range(1,20):
        for pivot in range(n):
            a=[(i,i==pivot,i==n-1) for i in range(n)]
            old=a[:]
            a.extend([1]*delta)
            buf=[0]*delta
            for i in range(n):
                buf.append(a[i])
                a[i]=buf.pop(0)
            a[n:]=buf
            assert a==[0]*delta+old
            slides+=1
assert 2**344<3**220
print("A139",walks,slides)
```

Expected A139 6561 2280.
