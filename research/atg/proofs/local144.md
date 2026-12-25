# PI-147 · Repeated reversible trials paid by the actual exits

Cycles 141–144. PI. Full marked [v1](../results/Z/cycle32.md). Compare [PI-143](trial134.md), [E138](../results/E/cycle138.md) and [PI-146](funded139.md). The representation is local. There is no search for scratch, no blank content premise and no external anchor at a known coordinate. The price is a different savings statistic. The input is serviced literally, so full-speed input motion alone can still saturate it.

## Result

Let B≥2 be logarithmic in m+k+2 and P≥B a given polynomial integer. A polynomial finite monitor observing the simulated rows can choose disjoint trials starting on any scan with arbitrary work contents, and stop after any action. On both tapes take position zero **relative to the trigger**, positive to the right. Stop also on the first step leaving [−B,P] on either work tape or halting. Between trials execute at least one ordinary update. Let s_i be logical duration, r_i the regular dispatch count below and D_i the larger positive part of the two work displacements **on exit**, zero if halting. For any halting execution of duration t one native compiler preserves answer and verdict within

    t − Σ(s_i−r_i) + Σ(100B+4D_i).

No cost per internal excursion or head reversal occurs. A second version is never slower, using accumulated credit from already compressed work to control admissions and early stops. There is no claim that it earns that credit on every computation. A misplaced trit or cursor, charged hidden-origin observation, failure to reach the stated time or nonpolynomial states would falsify the result.

## Load the two gaps

For each tape use physical coordinate x in the same relative units. Put H=2B, R=4B+2. Determine the actual origin if within 2B+1 to the left by [PI-125](unit110.md)'s restoring probe. Read all existing trits between −2B−1 and H inclusive and pad unreal negative sites with dummies. Return on the same known path. End at x=H+1, cut a=H, logical head p=0. Two tapes travel concurrently with the input held. All distances during load are O(B). Even checking every leftward site, moving back, reading the right half and positioning costs ≤40B per tape in parallel.

Maintain x≥H+1, a=x or x−1. The cache is [a−R+1,a]. Physical slots H<i≤a hold logical i−R. Slots i>a hold logical i. Slots i≤H are unchanged but the old entries of the initial cache need not be current. Every logical cell from the initial left end through a is in the shifted slots or the cache. Cells farther left are never edited and need no representation.

## Unit transport

The scan at x supplies the missing entry of [x−R,x] in either orientation. Before dispatch −R+1≤p−x≤0. Using both arrays, unroll until the first actual input move, emission, monitor stop, halt, region exit or either head reaching x−R or x+1. All scans use current trits, with logical wall clips known inside the band. Include every action on the last row. A first departure needs no scan of its destination. The other tape can be moving independently.

Move x one step toward max(H+1,p+H+1) using the updated p. On right movement set a′=x, deposit logical x−R and keep [x−R+1,x]. On left movement or stay set a′=x−1, deposit logical x and keep [x−R,x−1]. These are the only changed slots. At p=x+1 or p=x−R the required right or left movement follows, restoring the lag bound. A left event cannot require motion below H+1 because p≥−B−1. Emit on this very transition. No elapsed counter or precomputed trace is supplied. As in PI-146 use repetition detection at compilation. All state products including the two positions relative to launch, the monitor and O(B) trits are polynomial. Pay every scan row and destination width.

On any prefix of the trial one has r ≤ V, where V maximizes over disjoint update intervals labeled by a work head as in [PI-126](path111.md). Charge each interval its absolute endpoint displacement minus H, and each uncovered update one if input moved, output occurred, or this is the final update of the prefix. Take prefixes at dispatch boundaries. Peel the final dispatch or external events singly, then a longest final string of cursor moves toward an outer event.

The signed error p+H+1−x starts at zero. It ends at H+1 after a right event and −H after a left event. Before the string its component in that direction was nonpositive, by a stay or opposite move without overshoot. A stay at the lower clamp can leave negative error but cannot be followed immediately by a left move. Displacement therefore pays for the string.

## Live exit

Move x back to H+1 by ordinary left exchanges without logical actions. Every crossed site is restored to its own latest trit. At H+1 perform one stay exchange to leave a=H even if the cut was H+1. The entire edited initial region is again in control. Walk down writing those trits through the known lowest real cell of that region and back up to the retained p. All sites above H now have their actual contents. All sites below the initial region are untouched. Resume immediately. A halting trial needs no return.

For the current maximum positive displacement D, x≤D+R−1, so travel to H+1 costs ≤D+2B. A stay, descent including placement and return to p cost ≤D+16B, even at B=2. Both tapes in parallel thus fit 100B+4D including loading. Input stays fixed during both services and executes all logical moves and clips on the dispatches. Arbitrarily many right excursions up to P followed by return near launch cost O(B) total for load and restore.

## A funded policy

Use an ordinary controller that can save real updates outside trials, returning raw instantaneous configurations at eligible triggers. For example collapse stationary silent rows as in [A99a](../results/A/cycle99.md) and offer the next trigger at a block boundary. Track savings with saturation at 100B+4(P+1)+4R. At admission require ≥100B+4R. Reserve 100B for the pair of services. Account for s−1 earned per regular dispatch of s steps. End a live trial before another dispatch whenever remaining credit is below 4(D+R), charging 4D on restoration. Keep any surplus for later attempts. Use D at the current dispatch boundary. Starting from [x−R+1,x], a head advances at most R in a single dispatch. The next D is thus ≤D+R. The cap never cuts into the required reserve. This proves safety by induction, without knowing the eventual exit. Monitor decisions between ordinary blocks use the preceding state, avoiding any extra transition. A monitor can request a stop at any simulated row, accounting for all rows inside skipped blocks.

Thus paid trials can be used in the ordinary branch of [PI-132](original117.md). Use actual total savings, including outside savings less all charges. As in [PI-146](funded139.md), slack plus gain covering 2h(n+2)+h² on relevant tagged successes suffices. PB gives existence, an FP selector gives the algorithmic alternative, and verified selection requires guarded trace and coverage proofs as in [PI-89](induction65.md). The finite checks for the simulation use induction on tape arrays, cut exchanges and the credit invariant. This supplies neither the first saved updates nor a guarantee on how often input stays still. The one-sided trial region, admission and displacement costs still matter.
