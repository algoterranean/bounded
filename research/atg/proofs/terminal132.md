# PI-142 · Switch after completely unrestricted preparation

Cycle 132, PI. Full marked [v1](../results/Z/cycle32.md), fixed inclusive Q. Compare [G102b](../results/G/cycle102.md), [E109b](../results/E/cycle109.md) and [PI-141](restore130.md). Here the program can produce and reuse arbitrary dense data on **both** tapes for an unrestricted initial period. The saving comes from a terminal interval. It need only have order N log k, even when the entire computation lasts essentially N² updates. The cost of relocating the live data is crucial.

## Statement

Choose L≥1000 a multiple of 10 of order a fixed multiple of bitlength(m+k+2). Fix any polynomial-state deterministic monitor that triggers once at a live configuration of e, based on previously observed rows, current state and scans. Its cost and construction must be charged. Either work head may be designated at this moment. For the remainder call it Z and call the other A. Let the trigger be after t₀ completed updates of a success taking t=t₀+S on a positive word of N bits, with y remaining emissions including any final bit. Assume only on this terminal portion that

* every scanned position of Z differs by at most L from its position at trigger,
* A stays within L cells of the input, measuring positions from zero at all scans including the trigger.

No constraints on the stored trits, synchronization before trigger, number of turns, visible head choices, reading old data, origin returns or future edits within these bounds. Halting movement away from the region is irrelevant.

There is a uniform polynomial compiler that emits the identical answer and accepts on such a run in at most

    t₀ + .91 S + y + 400(N+L+2)

updates. A missing preexisting trit, an uncharged initialization or a later halt refutes this assertion. An absent trigger executes the original machine normally. A broken promise after a trigger may reject. There is no general detection of a future confined suffix.

## Save the old heads

At trigger postpone its row. The register holds the state and the previous output is append-only. Read Z through distance L in both directions and retain these trits, the central offset and any left clipping in control. Use [PI-125](unit110.md)'s at most six-step restoring probe before each uncertain left move. Count back to the starting point. An origin at the far endpoint can also be tested. No unobserved cell of Z will be needed on a promised path. Its physical tape is now free, although filled with arbitrary data.

Let i,j denote the current input and A positions. Walk both left until both origins, testing A by the same probe. Hold the other heads during tests. Simultaneous decrements until one reaches zero and a count of the remaining distance determine j−i in [−L,L]. For each input decrement deposit a trit on Z moving right, with one distinctive mark on the first departure and ordinary trits thereafter. Remember separately if i=0. Walk Z back across exactly those i cells, moving the physical input right once per cell, stopping upon reading the mark. Hence A is at zero, the input at i, and Z at a usable local base. Neither i nor j has to fit in control. Step onto the last written cell, then read it on the next scan. Reading each cell advances the input and on the marked cell Z stays. This handles i=1.

## Two strips, then a copy

Use logical blocks of L indices from zero and records of width d=9L/10. Eventually A and Z each carry one track. A block contains L original A trits together with the real input, sentinels and padding, and flags. The first half of the raw work block and an initial position flag with offset fit on one track. The other half plus input and endpoint information fit on the other by [X127b](../results/X/cycle127.md), since

    3^(L/2) · 2^(L/3) · poly(L) < 3^(d−2)

for sufficiently large L. Increase the fixed constant once. Reserve leading trits for physical start marks.

1. Stream A from zero in increasing blocks, preserving all raw data. To recognize index i, move the physical input left once per raw A step from i. At its left sentinel the corresponding A cell is i. Flag that position. Then walk the input right to its right sentinel in pace with A, and finish that block plus six further blocks. This reads through coordinate i+N+1 at least. Hold A and input while serializing each completed first track record to Z, from its local base. Keep blocks 0 through 3 in control instead of writing them. Thus the first physical slot is for block 4. Mark that slot and leave Z at the next free slot after the strip. There is at least one written slot.
2. Rewind A to physical zero by restoring probes and the input to its left sentinel. From there read in parallel in increasing coordinates through the block containing the right sentinel plus six full blocks. Fill the input component with padding after its right end. Keep the first four second-track records in control. Write the others as a second strip on Z following the first, with a distinct mark on its first physical slot and a last-slot flag. On both passes the first and last slot flags can be computed before writing by retaining a complete record. A first-strip record beyond the required region will never be needed.
3. Rewind Z from the end of the second strip to its start by inspecting aligned leading trits only. Rewind A again by probes. Copy the second strip in order onto A, stopping on the last-slot indication. Both physical heads can be rewound to the starts of their respective active tracks. On Z pass over the second-strip mark to the distinct first-strip mark. The A mark is the copied second-strip start. All intervening positions tested are initialized, even if the pre-trigger tapes were arbitrary.

This relocation costs at most 400(N+L+2) updates including loading the working windows. For a detailed allowance let H=N+L+2. Z capture uses ≤25H including probes. Initial head measurement and restoration use ≤15H. The first read covers ≤2N+8L+4≤8H coordinates. The second covers ≤N+8L+3≤8H. Each read plus writing takes ≤18H. Each A rewind with probes uses ≤60H. Strip walks, copy and remaining rewinds together use ≤80H. The initial shift to the live block below uses ≤10H. This leaves slack even for entry, flags, end tests and phase changes.

## Run to the inclusive deadline

Both tracks now have [PI-124](overlap109.md)'s center-zero layout with three blocks of radius, blank dummy negatives, seven cached blocks including 0,…,3, and slot r for logical r+4 to the right. Shift both windows together right by one block at a time until the center carries the position flag. It is genuine because the center was tested from zero through the sentinel in order. Recover A's signed offset from j−i. The extra six blocks suffice even for the outer cache when the center reaches the input's last block. Backward shifts stop at the encoded origin.

Simulate L-step epochs centered on the current input block. At most one block of input displacement occurs. A lies within two blocks of the starting center throughout. The only incoming and outgoing blocks are remote, so all changes are in the common interior. Run a full epoch by table lookup from the current windows and Z buffer. Shift both tracks concurrently at cost ≤d+1 (exchange one slot on a shift and use the preliminary left move on a reversal to the left). With dispatch and finishing ≤d+3 plus emissions suffices. Shift the aligned centers even on uninformative positions, preserving arbitrary new ternary contents. Hidden walls are known from the block flags or the Z cache. Buffer and deliver emissions in order, including any emission on the final halt. A last incomplete epoch needs no transfer. This proves the time bound, with any last dispatch taken from the relocation allowance.

O(L) symbols suffice. Enumerating products with the original control and monitor, finite-position counters and both tape orders, all legal scan rows, destination widths and the marker is polynomial in m+k. No register stores the earlier history.

## Consequence

Use h=24+9 ceil(log₂(2k)) as in [D101](../results/D/cycle101.md) and cutoff n≥10^6(L+h+2). On a tagged word of length N=n+h a sufficient condition for success by Q(n) is

    (9/100) S ≥ 2h(N+2) + 401(N+L+2).

This spends less than the guaranteed saving since y≤N and the exact difference is 2h(N+2)−h². More generally include existing deadline slack on the left. The stronger simple condition S≥10000(h+1)(N+L+2) suffices. Use k distinct virtual tags around this compiler and D94d's explicit blacklist of all words through the logarithmic cutoff. A long pulled-back miss forces an actual original error or a successful run missing the trigger, region promises or saving threshold. PB supplies existence through a polynomial. A fixed FP refuter supplies effective extraction. For verified use require the monitor and trace guarantees in T. The supplied-array checks use the same induction and [PI-89](induction65.md) conservation as PI-141.

This is an alternative to restricting the preparation. The semantic premise must cover every tagged success to obtain a batch. A path that leaves the Z region after its data were overwritten can invalidate a speculative trigger. There is no inference of unrestricted Many or either independence objective.
