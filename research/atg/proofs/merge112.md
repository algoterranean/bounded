# PI-127 · A single repair with additive state cost

Cycle 112, PI. Use the marked v1 table with q states, including unreachable ones, and the same accepting and rejecting halt conventions. For a supplied positive F of length n take any verifying answer a compatible in [D94a](../results/D/cycle94.md)'s sense. The emissions of e through update n+1 on F, frozen on halt, must be a prefix of a. There is an FP compiler that succeeds on F and preserves every success on every other input by its original inclusive quadratic deadline. Its state count is at most

    q + 32 (n+2) bitlength(n+2).

There is **no product with q**. All old rows are copied once with shifted halts and a new initial state. This is a state bound, not the marked bit length. Each of the 36 rows still needs the destination in the new width.

## Before and after a mismatch

Number positions from zero at the left sentinel and let time t be the number of completed updates. Until the first disagreement, the physical head has position t at time t. Compare data and right sentinel with F. As in D94a, run e in lockstep with its input head virtual, on the two actual work tapes. Hold any halt while comparing and preserve its emissions. The simulation path during comparison is **known at construction** from the fixed F, including states, work writes and head moves. On seeing the matching sentinel at time n+1, stop before simulating that transition and finish a as in D94a. The deadline includes the empty case.

A first disagreement happens at a position d∈[1,n+1], at time d. It could be an early sentinel or more data. From this point let the physical head stay or move left along a fixed route beginning at d. Release a held halt immediately, and execute any subsequent simulated halt immediately. At equality of physical and virtual input position use the actual input and the copied e rows on that very transition, following e forever. Before equality maintain

    virtual position v(t) < physical position p(t) ≤ d.

Consequently the next virtual step is the known step on F even when the physical head scans a bit differing from F. At a proposed left move that would cross the advancing virtual head, stay instead and release at equality on the next scan. At equality reached after a move the destination can already be the copied state. Thus a lagging simulation needs only the timing and current merge route, never the identity of the disagreement. There is no action after output on the last update. An unlisted halt that was held is released no later than the actual sentinel scan.

## Shared return routes

Round n+1 up to a power of two P. A singleton leaf d starts at time d in position d. For an interval of h consecutive leaves starting at l, arrange that any still lagging heads have coalesced in position l at time

    l+2(h−1).

For h>1, the left half reaches l at l+h−2 and waits h updates. The right half reaches l+h/2 at l+3h/2−2 and travels h/2 updates to the left. The parents thus receive one common state for all continuing paths. Earlier catches leave the tree. Dummy leaves have no realized mismatch. At the root any survivor is at 1 and one last step must bring equality, allowing the same crossing adjustment. The virtual trajectory is identical at each common time up to a catch. No mismatch-specific data is needed after merging. For an unrealizable route beyond the known trajectory one may reject. A first disagreement already at equality is handled by copying the correct row into the comparison transition itself.

The number of unrolled routing transitions is ≤(3/2)P log₂ P plus one. Each time-position node needs one state. Even granting n+3 comparison states, P leaf states, n+2 answer states and four finish states, the stated bound holds since P≤2(n+1). Precompute e on F only through 2P+2 updates. For every possible scan fill the real transition fields, using default transitions off the invariant. The old initial state must remain as an ordinary copied state for reentry by the simulated program. There is no hidden counter, test of a work wall or extra symbol. Construction, equality checks and route verification are polynomial in the supplied data. In T=PV₁ check the routes up the explicit tree and the physical and virtual configurations along supplied traces by length induction and [PI-89](induction65.md) conservation.

## Additive repair in a finite horizon

Fix a unary horizon b. On a supplied miss of length n one can alternatively use D94b if a is incompatible. More precisely, a wrong bit at index j already emitted by time n+1 can be contradicted by a new unit on j, using a where possible or extending by an opposite value at its next index. Each such unit costs at most 3(n+5) bits. Repeating it 1 through k times gives k witnessed misses of this same table through b whenever n+3k(n+5)≤b. This is a batch of the table being repaired. For a different target program the transfer needs a separate argument.

Compare [Z110b](../results/Z/cycle110.md). Working in state counts, a plateau of a minimum error count through b of depth greater than the additive cost rules out every compatible missed word that short on a minimizing table. Otherwise the repair retains every other success and gains the missed word. This is a genuine constraint on table optimization at the original deadline. It may still leave long misses for which the repair exceeds the cap. A smaller available cap, a lost last-update success or a collision of the purported common trajectories would falsify the corresponding step.

The closest construction is D94a, which uses a product of the state with the whole prefix bookkeeping. Also compare [G108](../results/G/cycle108.md) on moving a physical head toward a virtual one. The parent fixed-clock speedup note has no timing allowance for exogenous repairs in this model. No priority claim.
