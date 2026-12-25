# E119 · Synchronizing on unknown scans without a wall probe

E, Cycle 119 for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), two unrestricted ternary work tapes, any satisfying answer and inclusive Q(n)=(n+2)². Paper theorems. No separation hypothesis.

## E119a · Success-preserving transport from a finite history

Fix positive integers c,d. For every valid table f of marked length m and unary k≥1 put B=c·bitlength(m+k+2), M=(m+k+2)^d. There is a single FP compiler returning a valid table preserving every halting verdict and answer. For every t-step halting computation, with y emissions, the new time is

    C = Σ_blocks b cost(b)
      ≤ min(t, (6B+7)(1+U+2H)+y).

Here U counts steps whose pre-scan cache lacks at least one of the three scanned cells. H counts steps with a work left move of uncertain displacement. Both are computed solely on the given trace as described below. The exact block sum can be much smaller than its upper estimate. Any altered verdict or output, time overrun or nonpolynomial construction would falsify this result. There is **no separate wall probe**, including on long rapid head motion.

**History rule.** On each tape retain a partial array of the last known symbols within distance B of the logical head, at relative offsets, initially empty. At each step fill in the current scans, then update trits on a write. Shift each array opposite the actual movement and discard cells outside the radius. The input sentinels reveal any input stall. For each work head store either its exact position up through M or a certified lower bound in [0,M]. Begin exact at zero. Overflow converts to lower bound M. Update a lower bound by the prescribed signed movement, clamping to [0,M]. An exact zero left move certainly stalls. A positive certificate ensures a left step succeeds. If any work head moves left from **lower-bound mode with bound zero**, mark that update uncertain and forget that tape's whole array after the action. Stay and right are unambiguous. Counter updates and cache entries are therefore always valid.

**Block boundaries.** Make each uncertain step its own singleton, executed literally. Among the remaining contiguous steps start a new block on each unknown scan. So there are at most 1+U+2H nonempty blocks. At the first transition of each block the actual initial scans are available. Until the next boundary one can predict every logical action, including the final moves into cells to be read only in the next block. End before an uncertain step even if its current scan is known. Its next invocation sees the true scans because we will finish this block at exact physical equality. The cache before the next block records the simulated history, ignoring incidental scans of a shortened physical route.

This prediction is **compiled**, with no guessed length. The simulated state, arrays, modes and counters have poly(m+k)·2^O(B) possibilities. Follow this deterministic process from the starting row until a halt, a missing scan, an uncertain action or a repeated augmented state. In the last case, until the repeat no prediction required any unavailable data. The entire cycle is deterministic on these augmented states, so it repeats with all required data certified, even though exterior tape contents need not repeat. No halting run can enter it. That row may instead loop forever. Halt and boundary checks take priority. Thus every realized block of a halting run is polynomially long in the table parameters.

**Exact endpoint cost.** Charge each uncertain singleton one update. For an ordinary block compute in advance the output string Y, relative endpoint displacements and, on each work tape, the set D of positions whose trit at the end differs from the initial one. Every such initial trit was known on first access. Each scanned position is within B of that tape's start. Indeed no new observation beyond the initial scans is made in this block. Endpoints may be one further away.

For a live end, on each work tape let R be the minimum number of steps starting at zero relative displacement and ending at the computed displacement such that all D are visited at **step starts**. Stay is allowed. Restrict the walk to the span of the start, D and endpoint. Projecting the original walk onto this interval retains all required visits. Moreover this whole interval is legal even if the absolute position is unknown. Compute R and a walk by breadth-first search on the position and the subset of required visits completed. Mark a visit on departing a position, also on a stay. This has 2^O(B) vertices. One bound is 6B+7, by going first to the leftmost point, then the rightmost and then the endpoint, allowing one final stay. Set

    cost(b) = max(1, |Y|, absolute input displacement, R₁, R₂).

At a halt set cost(b)=max(1,|Y|). Every term is at most the original block length. Run the two work walks and the direct input walk concurrently, idling finished heads and emitting Y in order, at most one bit per update. Write the final trit on each required visit, preserving all other trits. At a halt the heads may idle throughout. The final update enters the next ordinary dispatch or the indicated halt, possibly with the final emission. The starting row itself carries out the first action. The new table appends no bits beyond these scheduled emissions. It need not reproduce the earlier times of emission.

At each live endpoint the three positions, entire tapes, simulated state and emitted string are exactly those of f. This proves the formula by induction. In fact any exact, synchronized implementation using these boundaries and reproducing those same endpoint tapes and stream must spend at least this block cost. Every net-changed cell requires a write, and every write requires a scan at the start of a step. At a halt and at uncertain singletons only the nonempty block and output bounds are needed. This last statement requires positive physical duration for each nonempty logical block and does not constrain other simulations.

**Construction.** Unroll a finite action chain for each dispatch row independently, computing each via the certified orbit and two finite searches above. Fill all 36 rows per state, preserving scanned trits on idle steps. Allocate initial state, legal defaults, shifted halts and correct destination width, then charge the full marked table. Even a polynomial-length chain for every reachable and unreachable dispatch row costs polynomial construction time and size. Startup is the actual first scan. There is no postprocessing, preliminary sweep or auxiliary clock. On supplied successful traces the guarded correctness proof checks the cache invariants, repeated-state exclusion, legal paths, durations and final tape equality by length induction on explicit arrays, followed by [PI-89](../../proofs/induction65.md) conservation. The upper bound needs only a valid walk of the claimed length. Optimality is a separate external assertion.

## E119b · Use on identical partners

Under PB substitute the E119a recompilation of [A99a](../A/cycle99.md)'s stationary shortening of e for the continuation c inside [PI-132](../../proofs/original117.md). The result gives a k-batch of original errors, or one missed F of e with the PI-132 partner conclusions measured on that c and this added guarantee on each actual partner G and tag i. Let N=|Gi|. The original e succeeds on Gi and, on its stationary-shortened run there,

    Q(|G|) < C ≤ min(t, (6B+7)(1+U+2H)+y).

Here m in B,M measures the marked stationary shortening. In particular the formula holds even when G=F. A long successful extension violating this strict test would refute the conclusion for the returned witnesses.

Keep [PI-118](../../proofs/unknown95.md)'s initial search on e itself. This substitution is justified by inspecting the policy proof. The continuation needs to be an ordinary polynomial-size legal table with success preservation at every length. Every short conflict extension defeating c defeats e. A short or ordinary miss of c is an e error subject to the same outside-list guard. The tagged columns simulate c by the virtual suffix only after all recompilation. If e misses Gi, the clean-tag guard returns the original batch. Otherwise c succeeds by Q(N), and its own observed wrapper miss forces time strictly above Q(|G|). Thus its time C gives the displayed bound. Neither c's earlier output timing nor equality of its tapes with e during a block is used. The same argument works with [PI-133](../../proofs/edges118.md)'s profile alternatives. The profiles and first sentinel records are on c, not on e.

PB gives existence. A correct FP first selector gives generation. With a verified selector the guarded implications use PI-118 and the E119a cache checks. No P versus NP premise enters. A source of sufficiently low U+2H on all successful tagged runs would give Many on that class. If needed, raise L polynomially first to make the inequality stringent.

### Comparison and limits

Consider a finite chain moving the input and both work heads every step between positions zero and one and emitting just on its last step. The first update sees unknown symbols. At the second update the other three cells are scanned. The whole remaining orbit is then known with exact wall distances and costs one halting step. This gives two updates even for a long chain. The path bound of [PI-126](../../proofs/path111.md) is saturated by input motion here. Conversely, moving one work head right at every step, as in [X115c](../X/cycle115.md), can give an unknown scan on every step. E119a preserves the last update but obtains no saving then. The two estimates do not dominate one another.

[E100b](cycle100.md) synthesizes bounded replacements against *all* neighborhoods of a row. Here a rolling certified history permits longer deterministic stretches and exact restoration at each boundary. [PI-125](../../proofs/unit110.md) retains a different representation across steps and pays for probing. The fixed-clock note in the parent repository §§4–6 treats other simulations. Compare [Ben-Amram, Christensen and Simonsen §2](https://cjtcs.cs.uchicago.edu/articles/2012/7/cj12-07.pdf#page=4) on fixed resources. No general speedup or priority claim. Next test whether a run with frequent cache misses can reduce transport by allowing different but safe live endpoints. PB ⇒ Many and both nonproof goals remain unresolved.

### Reproduction

Python 3 with assertions. Expected E119 23328. This checks bounded-span endpoint routing for one tape, not compilation or formal verification.

```python
from itertools import product
from collections import deque
count=0
for path in product((-1,0,1),repeat=6):
    x=[0]
    for step in path:
        x.append(max(-2,min(2,x[-1]+step)))
    for mask in range(32):
        dirty={i for i in x[:-1] if mask>>(i+2)&1}
        lo,hi=min({0,x[-1]}|dirty),max({0,x[-1]}|dirty)
        todo=deque([(0,frozenset(dirty),0)])
        seen=set()
        while todo:
            p,left,r=todo.popleft()
            if p==x[-1] and not left:
                break
            if (p,left) in seen:
                continue
            seen.add((p,left))
            for j in range(max(lo,p-1),min(hi,p+1)+1):
                todo.append((j,left-{p},r+1))
        assert not left and p==x[-1] and r<=6
        count+=1
print("E119",count)
```
