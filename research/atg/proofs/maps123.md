# PI-137 · Store the effect of each short block

Cycle 123, PI. Full marked v1, inclusive Q, two ternary work tapes. Combine [PI-135](marker121.md), [PI-136](packed122.md) and [D122b](../results/D/cycle122.md). The test of [X123b](../results/X/cycle123.md) defeats a shorter fixed code for the actual trits and a polynomial table of all accumulated return behaviors. A third implementation is available.

## Statement

Use D122b's checked advancing, return and final phases, with the first head synchronized to input. Tape two first advances on every nonhalting step. A return begins on the fresh blank. On a continuing return transition move that head left, hold input and first work head stationary and emit nothing. The transition may write either work trit. An exit halts or enters a final phase independent of future tape-two scans. Allow arbitrary legal visible exit actions. Assume at least one advancing write before return. Ordinary halting runs without a return are permitted.

For a trit z let T_z act on triples (return state, frozen input scan, first work trit). Return to the next triple on continuation, absorbing the visible exit action otherwise. Use absorbing outcomes with full destination, visible writes, moves and output. For a block v of L cells in order from left to right let T_v be its effect on a reverse scan through those cells, ending either at the first exit or at the next live triple. Thus T_uv = T_u ∘ T_v. Ignore writes to departed second cells. Only the origin, treated separately, can stall.

Fix 1≤d<L with L at most a fixed multiple of bitlength(m+k+2). Test by enumeration that the number τ_L of distinct T_v over all 3^L words satisfies

    2 τ_L ≤ 3^d.

A valid program failing the test or syntactic conditions may be copied unchanged. No promise about the global number of effects is required. The factor two records whether the block is first. Use the PI-135 parameters with B≥12L. The following recompiler preserves the output and verdict on every halting computation, never taking more steps. On each greedy silent 2B-term home excursion wholly in the advance phase, avoiding any halt or phase change, it saves at least

    2B − ceil(2Bd/L) − 2d

updates (use zero if this is negative). A false gain, an early-return exit delayed past its literal cost, a hidden code, or a superpolynomial table would refute this construction.

## Write with one block of delay

Keep the first advancing trit at logical zero separately. Split all subsequent writes into L-blocks. Hold the newest complete block effect and its flag in control, together with the current partial block, count r<L. During the first d writes of each new block, write the code of its complete predecessor, in order, one trit per update and moving right. Do nothing physical on the remaining writes. If there is no predecessor use no slots. When the block completes, the old predecessor is fully deposited and the new block becomes the held one.

Consequently all blocks older than the held one are written exactly once. A duplicate prefix of length min(r,d) of the held block's code has also been written, if there is a held block. The physical cursor is at the next free slot. No actual advancing step reads a written second cell.

Take PI-135's home test without requiring the second head to stay. All logical advancing scans are blank, so the 2B actions can be evaluated at the decision row. Run the scheduled code writes consecutively, one per update. Their number is at most (floor(2B/L)+2)d. Use at least one step and at most the original length. The first step also completes the pending cut exchange and stores the final logical trit at B. Keep the input stationary and retain all changes below B in control. The left-sentinel reset within the skipped excursion applies. Ordinary advances take one step each.

## Return with no read latency

Upon return the logical head scans the fresh blank. Run its transformation on one update. If it continues, process the held partial block literally in reverse, one update per cell. If a continuing computation has a complete block older than the held block, use this blank plus the partial steps to move left by min(r,d)+1 positions, idling any surplus. This lands on the rightmost trit of the newest older code. The prefix to cross is exactly the incomplete duplicate. The movement fits even for r=0. Whether there is an older block is known from the flag. Without an older block no movement is required. Any exit on this prefix acts immediately and cancels the remaining movement.

At the start of each complete block its effect is already known. Look up the result on the current triple. For an absorbing outcome take one update for the whole exit, including the last emitted bit if any. No further tape-two content matters. All prior writes on the stationary first tape are superseded by its final write. If the result continues and the block is not first, spend d updates reading the next older code from right to left, moving left on each step. Install the new live triple by the end of those steps. Preserve the first trit on waiting steps and install its updated value on the last one. Since the present block consumed exactly L original steps, d suffices without slowing the run. If the older code begins at the physical origin the last move may clip, harmlessly, since the decoded first flag makes further code reads unnecessary.

Process a continuing first full block in one step. Then perform the true origin transitions on the retained trit, using clipping and updating it on every continuing step. This also covers no full block. Use PI-135's work-one representation throughout, including a pending arrival on a phase transition. A stay installs the updated logical current trit. Any final input and work-one actions use the ordinary cut rule. Real tape-two movements and writes after exit can be discarded. No output queue, startup, reverse probe or flush is needed.

Every component of the live state, including partial words, map indices, counters, flags and code buffers, has polynomially many combinations in m+k. Explicit map comparison and composition are polynomial even when enumerating all 3^L candidates. Reject unused combinations legally. Charge all 36 rows, new destinations and marked width. Comparisons on supplied traces follow by induction on explicit block boundaries and the first absorbing action, as in [PI-89](induction65.md). If the partition and estimates are verified, this provides the guarded implications. All formal claims are on paper.

## Consequences

For [X123b](../results/X/cycle123.md) take L=8 and d=7. In the return phase a zero terminates the scan by entering the final phase. Fill unused return rows consistently with this rule. A block effect is determined by its trailing binary string (blank or one) following the rightmost zero, or by the entire eight symbols when no zero occurs. Thus τ₈≤1+2+…+256=511 and 2·511≤3⁷. No fixed injective raw content compression is required. The full monoid can still have at least 2^s elements. Keep PI-136's mixed marker and B=1000 bitlength(m+k+2). On the long name-one tests there are at least N−2B eligible excursions. Each saves at least floor(B/4)−14. For N≥10B+100 this covers 2h(N+2)+2 with h=24+9 ceil(log₂(2k)). The advancing tape's initially exhaustive ternary segment is included. Thus this particular obstruction falls even though the eventual answer can inspect old work.

More generally τ_{i+j}≤τ_i τ_j by splitting words. A collision between two distinct length-l words on every allowed entry triple for fixed l gives τ_l≤3^l−1. For a sufficiently large fixed multiple L=t l, twice (3^l−1)^t is at most 3^(L−1), so d=L−1 works. Increase the constant in B to absorb the fixed loss. This observation converts a finite algebraic identity into an actual saving. It does not imply that all tables possess such an identity at a uniformly bounded length. The word transformation representation differs from D122's enumeration of the entire monoid. No general linear-speedup theorem is invoked.
