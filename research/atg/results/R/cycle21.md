# R21 · PI-23 shared dyadic bank audit

R. Proposed implementation and rank signoff. Model v1, [PI-14](../../proofs/locality.md), [PI-16](../../proofs/criticality.md), [R19](cycle19.md), and [R20](cycle20.md). This checks the short and long bank interface, not a theorem about unrestricted selectors. All parameters below are fixed before any setting of the independent bits.

## Statement checked

For every 1≤K≤q^.01 let w=floor(log₂ q), H=(K+1)^6 w^B, N=floor(m²/(K² w^C)). Take U=ceil(T/p)≤O(w^u), for a fixed exponent u, with T the decision-depth cap and p the star probability in the restriction proof. Choose B and C large enough as below. At every sufficiently large q a single long routine can interpret one joint block at each scale. On every H<n≤N, if **any** of the K blocks at the corresponding scale decodes to an M-bit satisfying word on the current formula, it accepts and supplies such a word by the inclusive deadline. M is the actual maximum index. This assertion covers arbitrary data in other blocks, including malformed or shortened gap streams. A counterexample would be a realizable input and data setting on which a valid candidate is lost to timing, misrouting, malformed earlier blocks, state count or premature emission.

## Layout and capacity

Let t range over powers of two that occur as ceilPow2(ceil(√n)) on this interval. Thus √n≤t<2√n, there are O(w) scales, and their t sum is O(√N). Fix ℓ=2w+4 and integer c₀ dominating the PI-14 gap bound. The payload dimension is

    d_t=ℓ ceil(K c₀t/ℓ),

with K successive c₀t-bit blocks and less than ℓ padding. The evaluation count and data area are

    l_t=ceil(c₂ K U (H+t)/ℓ),     S_t=64ℓ l_t.

Take c₂ large enough to have l_t≥2d_t/ℓ and the strict pin margin below. All scales share the fixed field and inner matrix. Each scale's generator depends only on the scale and the displayed public parameters. In particular neither the selected candidate nor the exact n within the scale determines its matrix. This matters when several exact lengths in the same interval must be handled in one completion.

Word-align all scale areas in a single bank, rounding each upward by less than floor(w/3) bits. A directory of O(w) records of width O(w) gives offsets. The total required bits are

    O(KU(wH+√N)+w²)
      = O(q^.07 poly(w) + m w^(u−C/2) + w²) = o(m)

for C>2u. This is uniform even at K=1 and at the largest K. Thus one address tree of depth w−c₃ and words of floor(w/3) bits suffices for any sufficiently large fixed c₃. The same field has ample evaluation points since every l_t is o(m) and 2^ℓ≥4q². The constants may be chosen so the tree fits inside R12a's irregular prefix. Remaining overhead consists of the shared suffix dictionary, fixed-polynomial computations and the short states checked in R20. All are o(q). On each bank lookup use the designated input sentinel and two blank boundary cells at the leaf. A single fixed exit goes back to the group-reading phase. Keep coordinates on the first work tape, never a separate dictionary for every bit or block.

## Rank and order of commitment

For each t, the binary generator G_t has d_t input coordinates and S_t output coordinates. Its nonzero images have weight ≥S_t/8 by PI-14. A random p-restriction leaves ≥pS_t/16 free coordinates in each such support except with probability at most

    ∑_t 2^(d_t) exp(−pS_t/64).

Indeed p S_t ≥64 c₂ K T(H+t). Since d_t=O(Kt), this union bound tends to zero. All these conditions concern the same underlying random restriction as the decision-depth event.

Lock the original and edited short prefixes, costing O(KHT) pins on surviving stars. Under a fixed good restriction, process the dyadic intervals in increasing order. Within an interval consider a still unhandled candidate for which a valid witnessed pair with formula length there is possible, and choose its smallest feasible such n, then the least descending long-index list at that length. It suffices to consider pairs whose displayed prefix parses and verifies as an assignment, regardless of whether the machine currently fails. Do not rely on the arbitrary switching rule to preserve validity. A pair crossing the cap is irrelevant. Freeze its delimiter, guards and relevant answer bits as in PI-14. A subsequent eligible response of this candidate at this scale cannot be shorter by minimization or longer by the protected delimiter. On a later completion where this candidate is malformed there is no duty to solve that output. The minimum and guard argument is needed only when it is eligible. Every eligible such response is solved by the selected stream truncated to the actual maximum. Earlier scales with no feasible eligible response cannot become feasible after imposing more restrictions.

As each handled candidate is protected against producing any later larger eligible response by its delimiter, it needs at most one block. If it was eligible on some earlier observation but not after the pins, that only removes an obligation. Freeze nothing by declaring a bad candidate permanently bad while a later completion could still repair it. Stop the current scale only after no unhandled candidate is feasible there. At this point the **total** decision-path pin count up to and including this interval is O(KT(H+t)), using monotonicity of t. Entire earlier completed banks do not count against the current bank because their physical logical coordinates are disjoint. Choose c₂ so this pin count is strictly below pS_t/16. Every nonzero G_t image then meets a free position, so the transpose on those positions has full rank. Program all chosen blocks simultaneously, filling unused positions and padding arbitrarily. Freeze this whole scale, then continue. Committing a single scale once per candidate would be unjustified. The procedure is a finite existence argument and need not be run by the table or the selector.

## Native time and bad streams

After the h-trie and the H+1 test, count to N+1 by saturating sweeps. Compute t, the directory entry and all arithmetic counters only on the long branch. They fit O(w) bits. Reject n>N or enter the clean replay boot if that separate conclusion is requested. Every step so far beyond the trie costs O(nw+poly(w)) on n>H.

For H<n≤N compute all d_t transpose bits in order onto B. The first work tape holds the arithmetic, group index and address strip. Read one group in a bounded number of bank words at a time, using blank temporary B cells beyond the accumulating stream. Erase those cells before appending. Use the initial ℓ-bit input basis vector for the specified coefficient at each step, with ordinary bounded polynomial-in-w field powering. An absolute exponent a bounds per-group overhead by O(w^a). The raw data can be arbitrary. The control never stores a field element in a variable state space. Arithmetic, including the temporary scans, costs

    O(d_t l_t w^a) ⊆ O(K² U t(H+t)w^a).

Discard the <ℓ padding. The K streams on B must remain separated during decoding. One implementation appends a blank after each fixed-length block as the output is generated, rewinds the recorded total span by a binary counter, and reads blocks in order. Mark the end explicitly or count consumed blocks. A parse hitting a separator while requiring a field fails **that trial**. A successful truncation or a failed field skips only to its own separator. Do not erase all of B after a failed proposal. The next block may be the successful one.

Use moving counters and a tentative M-bit word on A as in R19. Cap positive gaps by n+1, never merely by M+1. Stop expansion on reaching M, including in a zero stretch. An early terminal, missing data or overflow before then is an abort. Verification uses only A and the read-only input, leaving B at the block boundary. Rewind, reset A and continue after a miss. No output escapes before verification. Total extra work O(K n w+Kt w+poly(w)) covers all verification scans, residual stream skips and counter motion. If a simpler repeated-stream sweep costs O((Kt)²), even that is absorbed by the transpose estimate.

Uniformly over this arm the time divided by n² is at most a constant times

    K w/H + K² U w^a / √H
      ≤ w^(1−B) + (K²/(K+1)³) O(w^(u+a−B/2)) = o(1)

by taking B>2(u+a+2). Deriving the exponent a does not require knowing B in advance. All loop and field values have O(w) bits even when H is a fixed power of w times (K+1)^6. The exponent concerns the fixed operations on these widths. Thus the inclusive v1 budget holds eventually; the trie and short routine are separately timed.

**Decision.** I see no remaining resource conflict for this layout. The two critical requirements are common generator parameters within each scale and deferring commitment until every required block at that scale is fixed. The long proof is conditional on the good restriction, the unchanged short-prefix event, and the stated composed-output complexity. No implementation of the complete machine or independent proof of unrestricted switch exclusion is asserted here.
