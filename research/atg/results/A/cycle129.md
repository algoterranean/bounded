# A129 · Pay for restoring the first tape after a writable return

Cycle 129, A. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Proposed mathematical result for PI and X review. Use the full marked [v1](../Z/cycle32.md), unrestricted positive inputs and any verifying assignment through the inclusive square. No separation premise.

## A129a · A one-sided bound on the last return position

Let a q-state computation enter a return phase at work-two position v on a fresh blank, with every position to its right also blank. On every continuing return step hold input and work one stationary. Allow arbitrary changes to both work trits and arbitrary output. Stop just before the exit action, which can halt or enter another phase. If R continuing steps end at v+D, D≥0, then

    3D ≤ R+6q.

A larger displacement on a terminating return would falsify this bound.

Each of the D edges from v to v+D is crossed an odd number of times. Of these at most 3q can be crossed exactly once. On first entry over such an edge the entire remaining half-line is fresh. The next state and work-one trit, together with the fixed input scan, determine the future evolution up to any crossing back over this edge or exit. Two equal such pairs at two single crossings would give identical remaining times to exit by translation. Neither trajectory ever steps back over its entering edge before the exit action. Their remaining times are different, a contradiction. The physical work origin cannot intervene, and prior output cannot be scanned. Thus R≥3D−2·3q. This is the elementary crossing argument behind [G128](../G/cycle128.md) applied to a terminal displacement. It does not require a fresh scan to be locally recognizable.

## A129b · Asymmetric spill storage with restoration

Fix b a sufficiently large multiple of 1000 of order a fixed constant times bitlength(m+k+2), b≥100000, m full marked length, k unary. Set

    d=.990 b,   f=.992 b,   s=2b−d−f+8.

Here and below decimal constants are exact rationals. Give a valid table three consecutive phases, allowing early halts and empty later phases.

* During advance the second head takes a right step on every continuing transition, including the transition entering return. The input and first head stay synchronized, including their stalls. On each aligned b-block the joint input and first-work data have a supplied dictionary with at most 3^(d−3) entries, including origin information and end padding. Require membership throughout advance. Each completed b-block written on tape two has a supplied dictionary of the same capacity including its origin flag and normal blank. Lists are supplied at compilation and can be checked for size.
* The return obeys A129a with no content, time, overwrite or turn restriction. It can halt or enter a final phase on a synchronized visible action.
* In the final phase input and work one remain synchronized. Their data and actions, state transitions and output are independent of tape two. Allow **arbitrary ternary writes** and later reads of all of work one. A direct advance-to-final change can use the same exit convention.

The promises suffice on all successful positive traces. For each such run of t steps, length N and y emitted bits the compiler gives the identical output and verdict within

    .9995 t + y + 1000(N+b+2)

updates. A lost answer, unrecognized last layer, overrun or superpolynomial marked table would refute this claim. Unlike [A127](cycle127.md), this permits an exit at an arbitrary point followed by genuine dependence on the saved work-one tape. Unlike [X127c](../X/cycle127.md), it uses no size test on the set of reachable return edits. The restriction to a fresh right suffix and stationary visible heads during return is essential to the present proof.

### Advance

Store input and tape one jointly in d-trit records, reserving a leading blank trit, mode and flags. Use blank records for infinite normal padding. Use the two-orientation [PI-125](../../proofs/unit110.md) cut, radius W=40d−1, with physical coordinate floor(d i/b) at logical position i. Its cache covers encoded coordinates a−W through a+W, cut a at the cursor or one to its right. Initially the cut is zero. Load the first 40 records into control on a single pass over the input, with blank work. Serialize remaining records from physical slot zero one trit per update, pausing the input. Pad through the block containing the right sentinel. Mark the leading trit of the first serialized record and rewind to this mark by counting modulo d, restoring it to blank. No rewind needed if no serialized record. Real input is now free. This costs at most 12(N+b+2) updates as in [E109b](../E/cycle109.md).

Use the same cut independently on tape two with width d, keeping the latest incomplete block raw, including its blank remainder and origin flag. Commit only completed blocks. In b-step epochs unroll the visible and advancing actions entirely from the caches with fresh second scans. For displacement ≤b move each physical head monotonically to its new scaled coordinate, concurrently. Each move exchanges the one remote slot changing sides or leaves the orientation unchanged on the first reversal step. An entire affected record lies in the common cache interior since the radii exceed 30b. Install the resulting changes there. All visible walls have encoded flags. This costs at most d+4 updates per full epoch plus its emissions. Charge a further b+4 for an incomplete epoch. On a failed lookup or promise one may reject. A halted run can omit unnecessary final transfers.

### Park the old tape

Freeze the first encoded tape, cut and cache. During return keep the first-work trit in control, including its latest write. Move physical tape one right by 3(N+1)+100b, using three full physical input sweeps as an odometer plus a fixed count. That parking point is beyond every meaningful first-tape slot since the logical tape never went past N+1. The return uses only this point and cells to its right. Keep the real input there at its sweep endpoint. Later the same three sweeps and fixed count reverse the parking motion exactly. Input in the logical computation stays at its recorded scan.

### Writable return

Use [A127a](cycle127.md)'s folded layers. Let h be the block holding v, for analysis only. Keep this center block raw in control throughout. On the primary tape retain d-trit slots to its left and for the center. Use f-trit slots to its right. The latter area was entirely blank regardless of the old slot spacing. At logical coordinate i the primary physical position is given by the continuous piecewise linear function with slope d/b up to (h+1)b, slope f/b thereafter, value zero at zero, rounded down. The side and offset suffice for computing relative movements. No absolute index is needed.

The auxiliary tower has one s-trit slot per layer j≥1 for the blocks h−j and h+j. Store their respective b−d and b−f spill trits, an expanded flag and an origin bit per side, plus first and outermost initialized layer flags. The two extra trits suffice for a physical slot-zero mark and padding. A new layer is initialized before reading any of it, with both sides unexpanded. Keep a flag in control saying whether any layer exists. On outward growth clear the old outermost flag. On first entering a side, decode its untouched primary code (blank to the right), place the leading d or f arbitrary raw trits in the primary slot and the others in the spill area. Thereafter use the entire raw word with no restriction. The first-layer flag recognizes the center on inward motion. The origin bit and offset prevent entering a nonexistent negative block.

Use a constant-radius window of four layers about the layer index, center at layer zero. A physical auxiliary cursor for layer j is at displacement js from the parking point. Use the slot exchange of E109b, reserving the leading trit at every physical slot, marked only at physical slot zero. At initialization set this mark and use unspecified defaults for uncached uninitialized layers. For clarity, with cursor j, slots i<j store layer i−4 and slots i≥j store layer i+5, ignoring the reserved trit. Moving right exchanges slot j, reading from its start and finishing at the next start. Moving left first steps to the preceding slot's end and exchanges it in reverse order ending on that slot's start. Dummy negative layers are ignored. The mark is preserved in both directions. Thus the head can rewind at any exit to the unique parking mark by testing each slot start, at actual distance cost plus one.

In b continuing updates the logical block index changes by at most one, as does its absolute distance from the center. The entire experiment, including intermediate excursions, newly initialized layers and rewrites, fits strictly in both old and new caches. Large offsets are never counted. Unroll the epoch, move the primary cut monotonically, move the auxiliary cursor at most one slot concurrently and install the local changes. The first outward departure and any crossing of the center are recognized by the flags above. The exit action may be taken separately, using the last live trits including the saved first trit, with its output and synchronization applied exactly. At halt no rewind is needed. At entry to final discard the now irrelevant second logical tape, rewind the auxiliary cursor as described and undo parking.

### Final

The saved first tape and its cut are available unchanged. For each first-work block use an untouched mode with its original dictionary, or a split mode with the entire ternary word, input and flags distributed over two d-trit records. This fits since 3^b 2^b poly(b)<3^(2d−3). Store the mode on the first tape. Physical tape two starts from its arbitrary position after the return. Take N+1+100b steps right using the real input and a fixed count. Regard the resulting position as the aligned coordinate of the first cursor, with enough physical room for every possible left move. Use a simultaneous cut of the same orientation there. Its initial cache is arbitrary. Uninitialized second records are ignored whenever the first record is untouched. On first modification install both full records inside the common interior. In particular install the current trit resulting from the return and the exit action this way, and take any single synchronized movement due at exit. The final computation now uses b-step epochs with both widths d, with arbitrary first-work contents, no restoration to the discarded logical second tape and at most d+4 updates per full epoch plus emissions.

### Time and construction

Write A for advance steps and R for continuing return steps. Up to the incomplete epoch charges and emitted bits the saving in advance is at least .0099A, and in final at least .0099 times its duration. During a full return epoch the primary distance is at most .992b+1. If its net leftward progress measured **in the part at or below v** is l≥0, the distance is at most .992b−.002l+1. Here l is the positive part of the decrease of min(i,v) between endpoints. The auxiliary transfer costs at most s+1, easily within this bound. Thus the return saves at least .0079R plus .002D for a terminal displacement D to the left, up to 3b+12 for rounding, dispatch and the incomplete epoch. Indeed the sum of positive decreases covers D. A terminal displacement D in either direction costs at most .0181D+2b+2 to rewind to the parking mark, since the final layer index is at most D/b+1.

* On a left exit D≤min(A,R), since v=A on an advancing switch. Hence the combined gain before lower-order terms is at least .0099A+.0079R−.0161D ≥ .0008(A+R).
* On a right exit A129a gives D≤R/3+2q. The combined gain is at least .0099A+.0079R−.0181(R/3+2q) ≥ .001(A+R)−q. For R≥100q we use the sharper expression on the left, which is at least .001(A+R).

**Removing a potentially expensive additive q.** During the first 100q continuing return steps only, remember the relative second position and maximum reached in finite control. On entering each strictly new rightmost position within this period, test its state, fixed input and first trit against the following precomputed table. Starting on an infinite virgin right ray, test whether within 100q further continuing steps the computation exits before it ever steps back across the entering edge. An exit may itself move left because its work-two effect is irrelevant. The test uses ordinary polynomial-time local simulation for each triple. On a hit stop the physical return at this entry configuration and use the precomputed output suffix, first write and visible exit instead. Print one bit per update using the triple and an index, not an entire arbitrary q-bit queue. The cutoff counters cost only polynomially many states. Tests even inside an epoch are part of its compiled unrolling. When a hit ends an epoch, charge its partial movement and finish as a partial epoch. Unprinted output of the current epoch precedes the precomputed suffix.

For R<100q every single crossing among the D edges to a terminal right displacement would trigger this shortcut. If the physical simulated prefix stops at distance D′>0, every edge strictly before that entry was crossed at least three times during the prefix. Indeed a single crossing would have triggered earlier since the omitted continuation never crosses back. Hence 3(D′−1)≤R. With no shortcut, 3D≤R. For R≥100q a shortcut can only reduce the rightward distance compared with the true terminal position, as its entry edge is never recrossed. Charge the saving for a skipped step as one full update before counting its emissions, so the bound .0079R still holds. No shortcut can skip a terminal left displacement. This removes the additive q from the timing bound. It is important because the eventual blacklist can afford length logarithmic in m+k.

This pays for restoring the historical first tape even after an unpredicted exit. No equation counts the same temporal gain twice. All phase changes, preloading, physical sweeps, incomplete epochs and exit actions fit the stated additive allowance. Output strings are buffered for one epoch then printed at one bit per update, including a possible last emission on halt or a separate finish update. No computation reads earlier emissions. All cache windows, temporary transfers, partial words and offsets use O(b) symbols plus the simulated state and polynomial counters. Enumerate every control combination and unroll the epochs at compile time, charging all 36 scan rows and new destination widths. The full marked table and construction cost are polynomial in m+k and the supplied dictionaries.

## A129c · Consequence at the exact clock

Take the advance premise of [PI-140](../../proofs/grammar127.md) with binary first-work prefix and a fixed number of exceptions only **during advance**. Its grammar estimate bounds both advancing dictionaries by q poly(b)(2·3^(1/3))^b. The strict gap to 3^.99 permits the extra flags and the three reserved trits for sufficiently large b. Thus A129b applies with no bound on subsequent edits to either tape in its active phase and no count of eligible trips. More generally use any small joint first dictionary with the second list of G128a whenever applicable.

For h-bit tags in [A99a](cycle99.md), put H=h+b+10. On positives of base length n>10^8 H the bound on the compiled success with N=n+h, t≤Q(N), y≤N is at most Q(n), since .0005(n+2)² exceeds 2h(n+2)+h²+N+1000(N+h+b+2). Use [E109c](../E/cycle109.md)'s order, applying each tag **after** compilation. Avoid all raw inputs through 10^8 H using [D94d](../D/cycle94.md), with polynomial total list length since H=O(log(m+k+2)). Thus no short input pays a prepass with an unjustified deadline. Each long pulled-back miss gives an actual distinct tagged error under the trace promises.

PB gives existence of this batch through a common polynomial horizon for the stated subclass. An FP first selector gives FP generation. Verified transfer would additionally require internal proofs of the guarded trace conditions, in particular the finite ray tests, timing and storage invariants. No mechanization or unrestricted theorem is claimed. The next target is a final phase using both historical tapes, where discarding the spill array is unsound. No priority assertion. Compare also the parent fixed-clock note on machine resources. All constants are chosen before any refuter reply.

**Finite control.** Python 3 tests rounding and the terminal-displacement inequalities only.

```python
count=0
for A in range(60):
    for R in range(60):
        for D in range(min(A,R)+1):
            assert 99*A+79*R-161*D >= 8*(A+R)
            count+=1
        for D in range(R+1):
            if 3*D<=R+3 or 300*D<=106*R:
                assert 99*A+79*R-181*D+181 >= 5*(A+R)
                count+=1
print("A129",count)
```

Expected A129 115150.
