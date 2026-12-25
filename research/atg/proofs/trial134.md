# PI-143 · A temporary interval with exact restoration after an arbitrary exit

Cycles 133–135. PI. Native marked [v1](../results/Z/cycle32.md). Compare [PI-142](terminal132.md), [X131c](../results/X/cycle131.md), [PI-125](unit110.md). Both work tapes can contain arbitrary old data and both may be needed again. A failed guess about the future geometry incurs a charged relocation cost.

## Statement

Fix a sufficiently large multiple L of 10, of order a constant times bitlength(m+k+2). Put H=N+L+2 on an N-bit well-formed formula. Use an explicit polynomial-state monitor updated on logical rows and choose disjoint trials at live **input sentinel** scans. Choose work order A,Z on each trigger. Write j,z for their current positions, for analysis only. Write x for input distance from this sentinel, initially zero. Use the region

    |position(A) − j − x| ≤ L,      |position(Z) − z| ≤ L.

No bound on j,z is required. Stop at a monitor signal, after any first movement out of the region, or on halt. Require at least one step separating successive attempts. After a failed check take at least the ordinary trigger step.

On every on-time success of t updates with y emitted bits let p count all trials including failures, S the number of updates inside accepted trials (even those soon leaving). A polynomial compiler gives the same output and accept verdict in time at most

    t − .09 S + 4000 p H + y.

Every trial for which Z initially contains blanks from z+L+1 through z+L+10(N+1)+40L inclusive passes. The guarantee is an upper time estimate. A damaged old symbol, misplaced cursor, timing violation or uncharged movement would refute it.


## Finite bands and empty storage

Capture the contents of [z−L,z+L] on Z and [j−L,j−1] on A, clipped at zero, including origin information, using restoring wall probes as in PI-142. Restore A to j. On Z move to b=z+L+1. Test the indicated run of blanks by ten full input traversals of N+1 steps each and a fixed 40L further steps, one Z movement per step. Even on discovering a nonblank, finish and reverse the entire prescribed travel, holding a failure flag. No work trits change. Thus both input and Z return to the starts of the test, regardless of wall positions. On failure move Z back L+1 and resume. On success the blank area is temporary storage. No physical marker is required for this test.

Set R to the next multiple of L at or above N+2 plus six further blocks. The corresponding A region is [j,j+R). Each forward traversal of those R positions can be accompanied by the physical input from x=0 to x=N+1, and then holding at that sentinel during padding. Counting offsets within the last data block and six extra blocks determines the padding count in O(L) possibilities. To return to the starts, reverse the padding moves and then the N+1 moves along the input (the full walk includes a departure on the far sentinel). Equivalently count R−(N+1) remaining steps including that departure. Traversals are monotone on A, never needing to cross its left wall. At j perform one restoring test to distinguish j=0. Combined with the clipped negative interval this locates every possible logical A stall. The scratch representation need not locate the absolute A origin if outside it.


## Relocate and run

Use PI-142's two d-trit tracks with d=.9L. Their contents at index r represent A at j+r and the input at distance r, including endpoints. Reversing input orientation preserves the bound on factor counts. In each encoding store the first L/2 raw trits on track one and the remaining half plus the input on track two. Allow extra flags in both tracks as needed, including a logical exit index within a block on track one. This fits by the same strict rate margin. Keep the first four logical blocks of each track always in the initial window during preparation, serializing the others on Z as two successive strips from b, using two R-cell traversals and reversals on A. Each strip has P=(R/L−4)d trits, 0<P<R. Mark the first and last records in each strip using fixed fields.

Copy the second strip to A starting at j and clear the read strip. All overwritten A trits have already been captured. First-strip storage, second-strip space and any temporary unary ruler needed below fit the test area since 2R≤2N+4+14L. Rewind both strips to their starts by aligned fields, staying on or to the right of both physical bases. The initial caches have real records 0,…,3 plus dummy negatives.

Run PI-142's epochs. The center follows the logical input block in oriented distance x. A negative relative index uses the separately held left interval. In all nonnegative blocks within reach the paired records supply both symbols. Keep Z's entire active interval in control. Track the signed A displacement from j+x and Z displacement from z. Unroll through the first stop, inclusive of a departing action, applying the logical monitor to all simulated rows. Before such an action every scan is represented, and a departure needs no scan of its destination. One shift of either track at most per epoch suffices. The physical input stays at the trial sentinel. The terminal live offsets can exceed the band by at most two. Charge ≤d+3 per epoch plus emissions. A halting trial may omit restoration.


## Restore at any live exit

Let x now be the logical input distance on exit. Flag this index in the current track-one block (including offset), held in the common interior. Move both windows back to center zero by the ordinary slot exchanges, bringing every updated record to the initial layout. Identify logical block zero from the input sentinel flag of the center. The first four blocks remain in the cache. No record past R is required by these shifts.

1. Move Z to the second strip start by the first strip's last record flag. Copy P trits from A to Z to repopulate that strip, then rewind both by their first marks. The marks on physical slots can be preserved during exchanges or reconstructed from the unique record indices 4 and R/L−1 carried by the nonmoving logical block fields. In the latter scheme put the indices' start and end flags on both tracks, so the first record remains identifiable regardless of edits. No absolute index is stored.
2. Walk the R positions of A forward, reading the second track from cache first, then the second strip. Install all second halves in their true positions, ignoring the temporary contents of first halves. Clear each read record. End A at j+R, Z just beyond the former second strip and input back at the trial sentinel (hold it there, using record flags for length). Back Z up to the end of the first strip. Scan only aligned record fields, recognizing its last flag amidst the cleared second strip.
3. In decreasing block order restore the first halves. Read each first-track record backwards on Z, clearing its storage, staying on b on the last trit, and finally process the four cached blocks. Move A down from j+R to j, preserving second halves. Starting at the flagged index x, move the physical input away from the trial sentinel once per **remaining downward edge** from j+x to j. The input therefore ends exactly at x, including x=0. Restore the negative A interval by a counted visit from j and back. Z is at b and its entire scratch space is blank again.


4. Bring the input back to the trial sentinel, depositing an x-cell tally from b with first cell distinguished. Handle zero separately. Walk back reading and erasing this tally. For each cell move the physical input and A one step outward. This puts them at x and j+x. Apply the retained signed offset on A to reach its true position. Move Z back to z, restore the saved and updated band there by a counted walk, and apply its offset too. Resume the old table in the actual state. Earlier emissions have all been delivered in order.

**Cost.** Every restore and load loop is a monotone pass or a fixed number of passes. To make the generous allowance explicit, initial captures and replacements take ≤100(L+2) updates, the check and its reversal ≤100H, two reads and reversals, two copies, both half restorations and all head positioning use fewer than 100 passes of length ≤2R+2 with at most one additional bookkeeping update per block. Here R≤N+2+7L. The initial and terminal center shifts, tally, offsets, incomplete epoch and all flags fit another 200H. These estimates sum to less than 4000H. Each full epoch uses ≤.91L plus output. Enumeration and the marked table are polynomial since all cached data have O(L) symbols plus monitor and row indices. The true N, j, z and x are never stored as arbitrary counters.

## Consequence

On a tagged word of length N=n+h, if

    Q(N)−t + .09 S ≥ 4000 p H + N + 2h(N+2),

then every success is transferred by Q(n). The monitor may be wrong on some trials. Unlike a compulsory terminal guess, that incurs a measured cost and leaves all later tape uses intact. Use [A99](../results/A/cycle99.md) on this compiler. PB yields k genuine misses in one polynomial horizon or actual tagged successes violating the budget. FP and T-verified selection yield the corresponding effective and guarded transfers, using explicit loop and cache induction as in PI-142. We do not derive the inequality from PB. Dense nonblank storage can block the test, and trials at only interior turns are outside the stated trigger rule.
