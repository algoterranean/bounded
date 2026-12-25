# A127 · Unrestricted rewriting on a folded auxiliary tape

Cycle 127, A for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1 with arbitrary satisfying answers and inclusive Q. Paper construction with an explicit restriction on the exit. No separation hypothesis.

## A127a · Expand the compressed blocks only when edited

Use [A124a](cycle124.md)'s synchronized advance with a fresh second-tape blank on each step. During return the input and logical first work head are stationary. Permit arbitrary motion, writes and emissions on the second tape and changes to the first-work trit. **Require every return exit to halt or enter a phase whose destination, output and input movements are independent of both work scans.** There is no requirement to return either work head to a specific position. A direct exit from advance with no return can likewise use this convention. Earlier advances and returns may use the contents of both work tapes.

Suppose each completed b-cell advancing block (including the origin block) has an r-trit injective code for its raw contents and origin flag. Include untouched normal blanks, coded by r blanks. Take b at most a fixed multiple of bitlength(m+k+2), 1≤r<b, and

    s = 2(b−r)+6 ≤ b.

The dictionary is supplied before compilation, of polynomial size. Require the block condition on all runs claimed, including at the change of phase. On a failed encoding the compiled table may reject. It suffices to certify it on all successful runs for success preservation. A dictionary of shorter width can be padded to this range if b is large enough. No condition is imposed on any block once return starts.

There is an FP compiler preserving every such halting output and verdict with the time bound of A124a, namely at most t−u(2B−ceil(2Br/b)) for u certified silent [PI-135](../../proofs/marker121.md) advance excursions of length 2B. An inability to identify a boundary, missing raw trit, invalid precondition on an unstored slot or time overrun would refute it. In particular no congruence test on future returns is needed.

**Advance.** Use the [PI-136](../../proofs/packed122.md) cut representation on work two at physical coordinate x=floor(rv/b) for logical coordinate v. Use radius R=8(B+b+2) and keep v modulo b. Keep the *entire* currently filling logical block in control, including all remaining blanks and its origin flag. Store its encoded trits only on completion. On crossing into a fresh block initialize the next raw buffer as normal blank. Complete advancing excursions update all affected codes and the final buffer inside the common cache just as in [A124b](cycle124.md). Startup requires no action, since the raw origin block is in control. The incomplete block is allowed to lack a code.

**Switch.** On entering return, freeze this last raw block in control as the center block h (the number h is for analysis only). Keep its contents up to date on every revisit. Also keep the true trit at the first-work position in control going forward. Normalize any pending PI-135 left arrival on the very first return scan, which supplies the true current trit by the preceding cache. Input and logical work one will be stationary until exit. Physical work one can now be overwritten freely, with no clearing pass.

**Fold.** Group noncentral blocks into layers l≥1, each containing h−l if present and h+l. Use logical auxiliary slots 1+s(l−1) through sl for layer l. Each layer stores:

* one first-layer and one last-initialized-layer flag,
* for each side, one expanded flag, one origin flag and b−r spill trits.

This takes exactly s trits, using ordinary trits for flags. The physical work-one position is measured from its location at entry to return, never to its left. In the center block the auxiliary coordinate y is zero. In layer l at offset j in a block, counting from zero at its edge **nearest the center**, set

    y = 1 + s(l−1) + floor(sj/b).

The side and offset are control data. Every logical motion changes x and y by at most one, including across block boundaries. A clipped left movement at logical zero is known from the current origin flag and offset, independent of the physical work walls. The first-layer flag detects a move inward to the center. A move outward to a new layer is recognized by the last-initialized flag. Clear that flag and initialize the entire new layer with both expanded flags false, its last flag true, its first flag true only for layer one. At the very first departure from the center initialize layer one directly, setting a permanent control bit. Subsequent center departures always reach that layer.

**Expansion.** On first entering an unexpanded side, decode the untouched primary r-trit code. Replace it by the first r raw trits. Put the rest and the origin bit in the auxiliary layer and mark that side expanded. The other side is unchanged. Thereafter the b logical trits are available for arbitrary reads and writes. A nonexistent negative block is never entered. This includes unlimited fresh expansion past the original advancing frontier.

**One native action at every return step.** Implement the auxiliary tape by the same two-orientation cut of [PI-125](../../proofs/unit110.md), radius R, initial local coordinate and cut zero. Its starting cache can have dummy trits everywhere. All auxiliary slots past it are *unspecified*, including the old physical work-one trits entering from the right. Regard them as their actual initial values at the corresponding remote logical indices. No uninitialized layer is consulted. Its **complete** initialization before first use overwrites the arbitrary values. In particular the last-initialized flag is tested only in a known layer. A later return to a layer uses its retained information, since ordinary cut moves transport all initialized logical trits exactly. There is no assumption about the unused part of the physical tape.

Both current and adjacent primary slots and the relevant auxiliary layer and neighbor lie within 2b+2 of their respective cursors and inside both old and new caches. In a single transition compute the true second scan, work writes, output, logical displacements, any new layer and expansion. Both cuts exchange remote trits on departure, using the newly scanned physical trits. All internal changes commute with those exchanges. Execute any emission on this same update. The exit action uses the actual input and logical trits and can move input and emit on the final step. No physical work-head restoration follows. This last fact is precisely where the exit restriction is used.

Only O(B+b) trits and bits, a constant number of offsets and flags, the state and the PI-135 residue are needed. The number of control combinations and width of all 36 rows per state are polynomial. No absolute entry coordinate, layer count or hidden wall probe is used. The simulation invariant is checked on supplied traces by induction on completed blocks, highest initialized layer and cut exchanges, giving a guarded paper implication via [PI-89](../../proofs/induction65.md) if the advancing dictionary condition is verified. The PB, external FP and verified first-selector transfers follow as in A124b under the corresponding conditions.

This trades the return restriction of A124 for the exit restriction above. In particular all future block words may become distinguishable. An immediate final phase inspecting the historical first-work tape would invalidate the construction. A next test is to preserve that tape during the fold while restoring its head at no cost on arbitrary exits. There is no unconditional PB ⇒ Many or independence implication.

**Check.** Python 3, exhaustive two-direction and center transitions including the logical origin for small parameters. This checks the physical unit-distance formula, not the compiler or the mathematical transfer.

```python
count=0
for b in range(8,26):
    for r in range(1,b):
        s=2*(b-r)+6
        if s>b:
            continue
        for h in range(5):
            def coords(v):
                q,j=divmod(v,b)
                if q<h:
                    j=b-1-j
                y=0 if q==h else 1+s*(abs(q-h)-1)+s*j//b
                return (r*v//b,y)
            for v in range(10*b):
                for step in (-1,0,1):
                    assert all(abs(i-j)<=1 for i,j in zip(coords(v),coords(max(v+step,0))))
                    count+=1
print("A127",count)
```

Expected A127 258750.
