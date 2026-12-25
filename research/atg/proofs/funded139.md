# PI-146 · A one-sided cache with a funded exit

Cycles 138–140. PI. Native marked [v1](../results/Z/cycle32.md). Compare [PI-126](path111.md), [X115c](../results/X/cycle115.md), [E119a](../results/E/cycle119.md) and [PI-143](trial134.md).

For every e of marked length m, unary k≥1, B≥2 at most a fixed multiple of bitlength(m+k+2), and polynomial positive unary M, one uniform FP compiler preserves **every halting run** in time ≤t with identical verdict and output. The gain may vanish. Both work tapes independently support arbitrary trits, writes and motion. Each is active until first reaching coordinate M. Total recovery costs ≤4B−2, funded by past savings. A lost last-update success or violated bound falsifies the theorem. No separation or PB assumption.

## A cache to the right

Maintain each active logical p and physical x exactly through M and a cut a=x or x+1. Set R=2B. Control contains [a,a+R) of the logical tape. Physical i<a stores its own logical trit, i≥a stores logical i+R. Initially p=x=a=0 and cache and tape are blank. Before dispatch 0≤p−x<R.

Scanning x gives the missing trit of [x,x+R] in either orientation. After editing these cells, set the cut to x+1 on a right move, x on a stay or left move. In the first case write the logical trit x and retain [x+1,x+R+1). In the second write the trit for x+R and retain [x,x+R). Other slots keep their meaning. No physical left move from zero is needed.

## Greedy dispatch

Take one or more logical updates through the first of these events, inclusive.

* A halt, emission, actual input displacement, or prescribed nonstay on a retired work tape.
* An active p reaches M, x−1 or x+R for its tape.

Input stalls are visible. A retired tape is at its logical coordinate and can be rewritten in place throughout. Give it the final trit and prescribed movement, with any stall handled literally. Every active scan is represented even if the final destination leaves the window. Perform all writes, moves, output and any halt together. No subsequent recovery is needed on halt. Compute dispatches at compilation by deterministic local iteration through the first event or repetition. A repetition before an event precludes a halting trajectory. Rejecting defaults suffice there.

During **startup** move each x one step toward the new p or stay at equality. For a dispatch of s updates the new nonnegative lag p−x′ is ≤ the old lag plus s−1, and ≤R−1. Maintain a credit C summing s−1 since the most recent retirement or initialization, saturating at R. When C reaches R use **centered** dispatches from the next scan. Move x one step toward max(0,p−B). Both modes make a left move at p=x−1 and a right move at p=x+R. Both lags remain ≤R−1 and bounded by the same C.

## Restore without a scan surcharge

At any live first arrival at M take d equal to the larger of the current active lags. Over d physical steps, with input, retired tapes and outputs idle, advance each active x to its p by right exchanges, holding a finished tape. The right exchange is the same cache operation with no logical edits. At equality for a retiring tape the entire prefix below M is raw. The final approach to M is a right move since x never exceeded the previous p<M. Thus a=x=M, and all cells from M on are blank, including the dropped cache. M was never previously scanned. On this last move set the tape to raw mode permanently. When d=0 make the same decision directly on the dispatch that arrived. No marker, probe or extra dispatch is necessary. Reset C to zero with any remaining active tape aligned.

The actual gain is Σ(s−1)−Σd over dispatches and live resets respectively. Each d≤C is charged to its own interval. Thus time never increases, even if there were zero saved steps and an arrival exactly before a last permitted update. The two arrays, lags, counters and native states have polynomially many combinations. Enumerate every row, charging all 36 scans, updated widths and halts.

## Path consequence

Cut at each reset and mode change. Within each piece score disjoint intervals as in PI-126, with one active work label per interval. In startup score a rightward displacement D by D−(R−1), and a leftward displacement D by D. In centered mode score either by D−(B−1). On uncovered steps charge one for any of input displacement, retired nonstay, halt, emission or first arrival at M, zero otherwise. For each piece take the maximum score V. Regular dispatch count is at most ΣV plus B per centered piece.

Indeed peel backward an external event alone or the longest remaining suffix of dispatches in which a head ending at a window event moved every time in the event direction. In startup its lag was zero before a right suffix (start aligned, stay at equality or left move) and ends R−1. A left suffix ends at zero from nonnegative lag. Thus the displacements pay the claimed prices. In centered mode measure signed lag relative to B. Its final value in the chosen direction is B−1 for a right event and B for a left event. Immediately before the suffix it is nonpositive unless at piece start, costing at most B once. Clipping a target below zero during a stay can leave negative lag at x=0, but a left suffix cannot start there. Removing such suffixes proves the bound.

Compose with [A99a](../results/A/cycle99.md) or [PI-132](original117.md). For a tagged success at N=n+h with duration t the exact transfer condition is Q(N)−t+gain ≥ 2h(n+2)+h². PB gives the existential alternatives, FP selection their effective versions. For T use explicit trace induction on these finite arrays, maximum and backward partition as in [PI-89](induction65.md). A proof of coverage remains necessary. Long input sweeps, early retirement and leftward startup traffic can still saturate. The paid-probe issue of X115c is removed here at a cost in scope of the displacement estimate. No unrestricted implication follows.
