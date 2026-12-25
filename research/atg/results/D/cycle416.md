# D416 · Two-block allocation converts a guarded actual wall-reading reply to many exact-width misses

Cycle 416, D. Dependencies [D392](cycle392.md), [R406](../R/cycle406.md), [R414](../R/cycle414.md), [L305](../L/cycle305.md), [Z267](../Z/cycle267.md). Original fixed verified D, unchanged marked v1 table e, 36 rows, both actual work origins, unread append-only output, inclusive Q(n)=(n+2)^2. This is a concrete conditional transport of one actual supplied halting reply (including authentic right-wall scans) to distinct canonical-width errors. It does not require a Batch-selector assumption, global trace totality, or a new D.

## 1. Guard on the actual original trace

Let F be a genuine positive old raw CNF of width n with supplied ordinary verifying witness a, and a supplied actual **halting** trace of origin e through its terminal update t≤Q(n), with emitted bit count ell and actual verdict. Let m be its maximum name. Choose two disjoint raw blocks A,B on complete clause boundaries, wholly data cells, with the following directly checked properties:
* A consists of a nonempty sequence of the exact name-one tautological clause (x_1 OR not x_1) in that literal order; B consists of a nonempty sequence of the exact opposite-order clause (not x_1 OR x_1). Their raw lengths g_A,g_B are positive multiples of 24. They may be adjacent or separated by arbitrary complete raw clauses.
* The source and physical post-row destination of the terminal update lie outside both blocks; at least one occurrence of the global maximum name m lies outside both blocks. Hence deleting either or both blocks still leaves exactly the same maximum name.
* Each block's ordered live crossing records at its own left and right cuts agree, with at most a fixed ordinary c records on each cut. Directions and the complete post-row state, full work tape contents and real work-head coordinates agree in the paired lists. No comparison of append tape contents or absolute input coordinates is imposed. In particular arbitrary same-side returns and right-wall visits elsewhere in the trace are allowed.

These are tests on the actual raw word and actual supplied history, not a grammar assumption on a future selector reply. Let T_A,T_B be the counts of original native rows whose scanned-cell source lies in each block, and E_A,E_B the counts of bit appends on those same rows. These numbers are directly supplied by counting the constantly many local visits (at most 2c) and taking actual trace-index/output-length differences, not by arbitrary aggregate row counting.

## 2. Full explicit-time replay and exact native clock

For any nonnegative copy numbers r,s form F_{r,s} by replacing A by r copies of A, B by s copies of B, in situ, retaining all the other raw clauses in order. Every F_{r,s} is a valid positive raw CNF with the **same** maximum name m, and the original a verifies each: the only added/deleted clauses are complete tautologies and no indexed variable outside them changes. It has exact width

    n_{r,s} = n + (r-1)g_A + (s-1)g_B.

Apply the one-block variable-copy local-visit reconstruction of R414 first to A. It constructs the complete explicit-time halting trace through its prescribed terminal time t_A=t+(r-1)T_A (including r=0 direct deletion; t_A is always nonnegative). There is no requirement that this intermediate run halt within Q(n+(r-1)g_A): we have an explicit actual finite run ending at t_A, not a claim of native success. All retained B and exterior local visits remain in their original local order, with correct matched relocated cut profiles. In particular B's left/right crossing signatures still match, its source-row counts T_B,E_B are unchanged, and the genuine terminal remains outside B.

Apply R414 again on this **supplied-constructed full explicit-time replay** to B, with s copies. The resulting explicit-time terminal trace has exact time and output length

    t_{r,s} = t + (r-1)T_A + (s-1)T_B,
    ell_{r,s} = ell + (r-1)E_A + (s-1)E_B.

The terminal verdict is the original verdict. These are counts of actual source rows; no boundary transition is charged twice. The original real left and right sentinel rows are still genuine: the rightmost exterior is simply translated by the total length change, so every original right-wall scan there occurs at the new true sentinel and its real clipping is preserved. No scan of an old right wall is misinterpreted as a new interior data cell. All work actions have their original physical effects because ordered seam profiles match and no work-origin query was invented. The append tape is genuinely rebuilt in the new chronological visit order, not assumed to retain the old bit sequence.

Now truncate the actual explicit-time trace through the final t_{r,s} to the target native Q(n_{r,s}), or freeze its actual final configuration to that clock if it halted earlier. This is R406's ordinary bounded field repacking. If the terminal time is later, the new native computation is genuinely a timeout; otherwise it has the claimed verdict and emitted count. Intermediate halting replay is only a transport object in this proof and incurs no relaxed final clock. For fixed c, R414's constant-type visit-order reconstruction and R406's final repacking are pure bounded-number constructions from the supplied old trace and copy parameters. The two sequential applications do not assume the existence of a new actual trace on arbitrary input. All times, positions, row and output bit indices are polynomial in the old supplied trace length and the charged target width; when r,s are from the allocation below each is ≤n'/24 and the intermediate width is at most n'+g_B, while t_A,t_{r,s}≤(1+r+s)Q(n).

## 3. Checked exact-width lattice allocation and output separation

Fix the actual canonical target width n' of the original normalized q. Let

    D' = n' - n + g_A + g_B.

The arithmetic gate consists of nonnegative r0,s0 and positive ordinary integers u,v such that

    g_A r0 + g_B s0 = D',
    g_A u = g_B v,
    s0 ≥ k v.

All are checked bounded-number equalities/inequalities. One may find them by a finite bounded scan at the prechosen n', or use a supplied pair. More economical u,v are the reduced ratio; no Euclidean-algorithm or arbitrary CRT totality is needed for the guarded implication. For equal block lengths one may take u=v=1, so at least k+1 allocations exist whenever the total target copy count is ≥k. In general u=g_B/24, v=g_A/24 always gives a (possibly nonminimal) positive equal-length exchange; a particular D' can fail divisibility or have too little allocation range. We do not silently treat such targets as covered.

For j=0,...,k put

    r_j = r0 + j u,
    s_j = s0 - j v.

These k+1 allocations have the exact SAME raw width n', independently of j. They are pairwise different raw positive CNFs: count occurrences of the exact ordered clause (x_1 OR not x_1). The fixed exterior and unedited intervening clauses contribute the same number for every allocation; A contributes r_j g_A/24, B none. This count grows strictly by u g_A/24 on each successive allocation, because the two orders are distinguishable in the native raw grammar. Even adjacency or existing exterior clauses of the same kind does not affect the argument. This is only an external count proof; an actual bounded construction can simply compare the generated raw words pairwise and check the native parser.

The guaranteed misses among these allocations obey the following separate, directly checked sufficient conditions.

* **Rejecting verdict.** Every allocation is a genuine miss: either the actual execution times out before the relocated terminal row, or it reaches that rejecting verdict within Q(n').
* **Unequal emission slope.** Put delta = u E_A - v E_B. Then the eventual emitted length on allocation j is ell_0+j delta, where ell_0=ell+(r0-1)E_A+(s0-1)E_B. If delta is nonzero there is at most one index having eventual emitted length exactly m. Every other allocation genuinely fails, either by timeout or by wrong length (or rejection). Skip that one index if it exists; k distinct exact-width misses remain even if that index would have been a genuine success. The exception is not assumed to remain a miss. If delta=0 and ell_0 differs from m, all k+1 allocations fail by the same argument.
* **Equal correct length.** For delta=0 and ell_0=m with accepting verdict, length alone gives no conclusion. Check the actual reconstructed output and native V on each allocation; retain only actual misses. One sufficient guard is E_A=E_B=0 together with all original appends lying in a single retained exterior segment (one of the three regions outside A and B). The two replay steps preserve that segment's local visit order, and the other segments and both copied blocks emit nothing. Consequently its entire output string is unchanged. If a retained clause was falsified by this original length-m output, it remains falsified. More generally, the actual candidate test handles any other case, without assuming that arbitrary reordered appends preserve a bad assignment.

Under any of the guarantees giving at least k misses, bounded comprehension on the actual replay and pairwise raw checks produces k distinct positive native words at the unchanged canonical width, each with its supplied actual failing trace. The original L305/Z267 padding-map guard remains necessary to transfer them into a canonical Batch valuation; k=1 gives the corresponding L2 reply. The accepting equal-correct-length case may fail the actual test and is a residual, not an assertion of general D coverage. All allocation counts, retiming arithmetic and chosen k are charged in the explicit target and source data, and no variable-width Good trace totality is invoked.

Finite control [allocation416.py](../../experiments/allocation416.py) checks 21 actual serialized exact-width allocations across three original wall-reading machines: unequal emission-slope accepting, genuine reject, and zero-block-emission concentrated wrong assignment. It checks actual matching cut records, complete explicit-time row/output totals, authentic relocated right-sentinel scans, retained positive witnesses and pairwise raw distinction. In the slope family exactly one allocation genuinely returns a verifying answer and the other six are misses, demonstrating why the deterministic skip is necessary. These are concrete finite controls, not evidence that unrestricted D outputs satisfy the allocation gate.
