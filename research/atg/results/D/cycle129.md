# D129 · Scouting ahead of the simulated input to repair and normalize

D for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Mathematical submissions, full marked [v1](../Z/cycle32.md), all satisfying answers, Q(n)=(n+2)² inclusive. No separation premise. The assumptions below are restrictions on the observed programs. No novelty assertion.

## D129a · Moving the first physical sentinel observation forward

Suppose an explicit finite controller with S states can present the input of e by successive requests. On the initial left sentinel and then for positions 1,2,… through the right sentinel, request the next symbol exactly on the first **scan** of that position. At all other times reconstruct the exact transition row action including destination, both writes, movements and output, requiring no further input. This permits arbitrary actual reversals of e. The controller knows e's state, the current two work scans, its own state, and whether the sentinel was previously requested. It cannot inspect the new input symbol when deciding to request. On request use the symbol to supply the row. Update the controller using the available data. After the right-sentinel request, ordinary direct simulation is allowed for D129a. For example one may recognize new positions by writes on synchronized work, with older data scans ignored. The controller assumptions need only hold on on-time successful positive runs for preservation. Wrong actions on a promised success or a missed deadline would refute the result.

With polynomial overhead in the marked size, S and the [R120a](../R/cycle120.md) observer cost, one can preserve every success and also repair any listed positive word F satisfying the following conditions.

* The candidate dictionary covers F. The controller is faithful through the first scan of the last data bit including that update, with no halt through that update. Take F nonempty.
* Let u be the update number scanning this last bit for the first time. With p bits emitted through u, the printed prefix extends to a verifying candidate of length v, and u+max(1,v−p)≤Q(|F|).

Keep the physical input cursor on the next unrequested symbol. On every request through the last data bit, advance it once on the very same update. Otherwise hold it, while serving the actual work actions and emissions. Its first physical sentinel scan is now update u+1. R120's observer uses the forward data requests, and monitors all output through u. If a compatible answer is available, use that scan as first suffix emission or empty finish. A still-live original success must have had at least this much remaining time. On abstention, the physical input waits there until the right-sentinel request, where direct simulation can resume immediately. If the simulated program halts earlier, give its answer and verdict immediately. This covers also the empty input which can use direct simulation. Unused combinations take legal default actions. The controller, dictionary, suffix chains, counters and all 36 rows with the new destination width and marker are charged. The monitored work symbols are the actual native ones, including clipped moves. No gate or preparation is evaluated by the running table.

**Test.** In [X121b](../X/cycle121.md) fill the synchronized counter rows as described, halting on off-format data or entering its terminal query as specified. First position one was already seen in the initial three moves. Keep its bit through the initial repeat. Each later data phase starts with a fresh request. On a descent after departing i, the interior has binary trits and the wall alone has blank. On ascent the first blank marks the returning frontier. Extra pairs use prescribed moves (retain the boundary case i=1). These rows need no previous input bits. The terminal query can retain its single frozen scan. Thus this controller works with arbitrary additional data written to the advancing tape, including the countdown variants with this input schedule. On the exceptional length N=24·2^s, the last data scan occurs by Q(N)−2 since the remaining sweep takes at least 2N moves. A single candidate zero suffices on the designated tautologies, with silent history. The previous physical scan was too late even to accept. This repair leaves the second tape entirely uncompressed.

## D129b · Exact length-preserving literal normalization

Require now that the controller also supply all rows after its right-sentinel request without any more input. It may compute with both work tapes. Fix positive unary k and W≥24 at most a fixed multiple of bitlength(m+k+S+2), where m is full marked length. Take r=max(1,ceil(log₂ k)). There is an FP construction of k tables, polynomial in these parameters, with the following consequence of PB. Either there are k distinct actual positive failures of e in a single polynomial horizon, or one actual missed word of e in that horizon escapes the test below. For the unconditional alternative on arbitrary tables, a successful run violating the controller condition may also be returned. A failure of the distinction, a shortened clock or an uncharged request would falsify the construction.

**Test on a word G.** Follow e with the controller until the first time W nonrequest updates have completed, before the right-sentinel request, using only the requested input. Activate then, before the next request. If the controller makes illegal requests use a fixed convention disabling further requests. One can simply run the synthetic controller with its reconstructed rows even on an unsuccessful input. The activation test uses this synthetic computation up to Q(|G|), stopping on halt. Failure of activation is an escape. After activation, count eligible pairs starting on still-unrequested bits, independently of any later halt. Parse each clause's literal positions as disjoint pairs (1,2),(3,4),… . A pair is eligible if its two encoded literals are different and together have length ≤W raw bits. Fewer than r eligible pairs is the other escape.

**Implementation.** On raw input F present to e the word G formed by sorting each of the first r eligible pairs in ascending or descending lexicographic order according to a different r-bit label per table. If fewer pairs occur, use the available ones. This preserves all verifying assignments and raw length. Both activation and pairing are well-founded. Before activation the words coincide on all requested bits, so both synthetic computations activate at the same time and requested prefix. The first possible changed pair begins strictly after this prefix. Sorting preserves the endpoint and eligibility of each disjoint pair, even with unequal literal lengths. Thus on G itself the test identifies the same pair intervals. If it finds r, G determines the label.

From the very first update advance the physical input through one position per step while space remains in a W-bit queue. At a request the front symbol is consumed that same step, or taken directly from the physical scan on an empty queue. Append the raw scan on a consumed slot or while there is room. Before activation each nonrequest therefore adds one known symbol unless the right sentinel was seen, in which case the entire residual suffix is known. Left sentinel at the initial update is consumed directly. At activation the queue contains W raw symbols or the full remaining input. While active refill on each request if there is more input, freezing at the sentinel. Keep a separate buffer of a reordered pair until exhausted, still consuming one raw queue symbol per request. On the first bit of each potential pair the next W bits suffice to detect both ends, compare and reorder, or leave the pair alone. Track clause pairing and token alignment by a finite forward parser. The chronological steps of e after activation do not need to agree with those on F. Its actions are served on G. After the sentinel request use the controller alone. An apparent activation after the deadline can do no harm. No clock counter is needed.

The work scans are genuine. Each native action performs one simulated work update with the actual write, movement, clipping, emission and possible halt. The physical input action is the queue action. Offline table enumeration takes polynomial time using O(W) buffered bits, e's state, the supplied controller, parser flags, r and counters. Include all new widths, rows and halts. No queue drain is required.

Apply PB to each table. From a witnessed miss on F compute G externally by the same bounded prefix test and sorting. If e succeeds on G with the claimed controller, induction over the real updates would make the wrapper succeed on F, including an emission on the last permitted update. A real success violating controller correctness is explicitly detectable on this run. Otherwise G is an actual witnessed failure. An escaped G yields the second alternative. In all other cases the labels force distinctness. An FP selector gives generation. For a verified selector the guarded statement including controller violations uses only finite induction on the supplied traces, parser and bounded queues with [PI-89](../../proofs/induction65.md) conservation. This is a paper implication.

**Scope.** Compare [D101](cycle101.md) and [PI-134](../../proofs/passive120.md). The changed resources are the actual time of input observation and a paid queue of future raw bits. No post-sentinel output charge is ignored. Empty and unit-only words alone defeat the unrestricted eligibility premise. One can combine with [PI-118](../../proofs/unknown95.md) by selecting a label omitted by its provisional error list, then applying PB only to this wrapper at the preassigned horizon. Any outside-list original miss gives the batch. The remaining list must have an escape or the controller must fail on a success. Next seek simultaneous removal of escaping words by observers on the scout stream. A generic table reading old bits can violate the controller assumption. Neither unconditional PB ⇒ Many nor either independence objective follows.

**Control.** Python 3, enumerating unequal-length swaps and prefix activations on three disjoint pairs.

```python
from itertools import product
n=0
lit=["010100101","011100101","010100100101"]
for w in product(lit,repeat=6):
    for start in range(7):
        for tag in range(4):
            data=list(w)
            i=0
            for a in range(0,6,2):
                if a>=start and w[a]!=w[a+1] and i<2:
                    data[a:a+2]=sorted(w[a:a+2],reverse=bool(tag>>i&1))
                    i+=1
            assert len("".join(data))==len("".join(w))
            ids=[a for a in range(0,6,2) if a>=start and data[a]!=data[a+1]][:2]
            assert sum((data[a]>data[a+1])<<j for j,a in enumerate(ids))==tag%(1<<i)
            n+=1
print("D129",n)
```

Expected D129 20412. This control checks the label extraction, not arbitrary tape simulations.
