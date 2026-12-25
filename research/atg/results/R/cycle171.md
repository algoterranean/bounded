# R171 · A single reverse sweep suffices for an unknown answer length

Cycle 171, R for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [marked v1](../Z/cycle32.md), inclusive Q, any satisfying assignment. Paper arguments. No priority or separation assumption.

## R171a · Audit of the paid maximum measurement

At a live physical first right scan take a positive word of length n, a selected period-p row verified on this word as in [A167b](../A/cycle167.md), and the exact length l≤M of the already emitted prefix. Require that prefix to agree with the row and l≤v, the true largest name. Both work tapes are expendable. PI's reverse measurement costs at most

    n+2+sum_i floor(i/B)

for any unary B≥1, summing over literal **occurrences** of index i. The following proof also handles arbitrary prior trits. The n+2 term covers starting left, reading n data bits and accepting on the left wall. Parse the tokens backward. Count the current run length and the running maximum in blocks of B, keeping both remainders in control. The work head marks the current quotient, and the end of the marked interval is the maximum quotient. Use base, interior and end trits. Initialize the base on the right-wall action. When the maximum quotient is zero use the base as both endpoints and a flag for this case.

On completing a block move right one cell. If departing from the end, turn it into interior unless base, and flag the destination as a new end regardless of its old content. Write that new end on the next action. Between block advances at least three raw moves occur. Equality with the maximum quotient is thus known when comparing remainders, including the instant of a quotient advance from below, when a zero remainder cannot exceed the old remainder. On the sign following the reversed stroke run, rewind to the base by holding input for one left work move per quotient cell. Resume data processing on the very scan seeing the base. No scan beyond the marked interval is relied on. Issue one periodic bit whenever the running maximum grows above l, skipping the first l increases. This uses at most one output per action. One unmarked cell mistaken for an end or a required extra return action would refute this audit.

## R171b · Eliminate every reset charge through the common horizon

For every b, any such invocation with n≤b can instead finish in exactly **n+2** updates, starting with the pending right-wall action. Both work heads can start at any cells on arbitrary contents. The state count is polynomial in p+M+bitlength(b+2), per offered row. A lost output, unknown trit used as data, timing overrun or excess state cost refutes the claim.

Let w=bitlength(b+1). View the reversed input as tokens indicating a stroke or another token. Runs of strokes are the unary names. Process w tokens per block, with a possibly partial final block. At the beginning of a block write m for the largest completed or partial run length so far and r for the trailing run. In finite control retain exactly

    h=min(2w,m),       g=min(w,m−r).

Both start at zero. During a block, before its first nonstroke, each stroke increases the maximum iff g=0 before that stroke. Replace g by max(0,g−1). Truncation cannot generate a spurious growth because the block takes at most w strokes. After a nonstroke track the exact trailing run y≤w since the latest nonstroke. Increase the maximum iff y exceeds h. Throughout the block increase h on growth, saturating at 2w. Keep the total growth z≤w and whether a reset occurred. As in R171a output at every growth beyond the first l. In particular the first growth after a reset is never lost, even if this is the last block.

**Restoring the next threshold.** The work tapes supply d=min(2w,m−r) for the values at the **start** of this block, by its end. The next h is already known. If all w tokens were strokes, the next g is max(0,d−w). Otherwise it is min(w,h′−y), with h′ the updated h. Indeed a reset bounds the final y by w even if h′ was saturated. Save this block's update to the true counters as a finite descriptor. The maximum increments by z. For a reset the tail becomes y, otherwise it increments by w.

**Counter schedule.** Use a w-cell segment starting at each current work position and extending to the right. The counters are one block behind. During the first w raw scans of each block write the updated m and r, low bit first on separate tapes, moving right each time. During the very first block write zeros without consulting old contents. For later blocks apply the previous descriptor to the stored binary counters. The remaining addends and carries are bounded by w+1. For a reset overwrite r outright. In the same control lookup subtract the two new digits with borrow and accumulate the difference, truncating the accumulated nonnegative low-bit sum at 2w. The digit weights 2^j can themselves saturate at 2w. Final borrow vanishes and the counters fit because m,r≤n≤b. Thus d is available. Walk both heads left w times unmodified, returning exactly to the starting cells, then keep them still for w scans. No boundary probe, fresh region or erased tape is needed. All 3w updates concurrently read the input and serve the output rule. An early left wall accepts immediately without needing any unfinished descriptor, digit operation or head return.

The right-wall scan starts the left move and the finite counters. Each data scan takes one step left, recognizing a reversed token on its third bit. The output phase is maintained modulo p. The final left-wall action accepts, including for the empty conjunction. All figures include token decoding, both hidden origins, possible partial final blocks, and every output. The digits themselves reside on tape. There are only a constant number of finite registers of size O(w+1), plus the prefix countdown and periodic row. Enumerating the product and all 36 rows with exact widths, marker and moving halt destinations takes polynomial time in the stated budget. No factor proportional to b is used for states. A fixed polynomial horizon can thus be chosen before constructing the provisional list. No guarantee beyond b is needed or inferred.

## R171c · Stop at the last required large occurrence

For any unary threshold U≥1 and cap C≥1 a passive observer on the original physical walk can report the number of literal occurrences of index >U at first right scan, exactly when at most C and with overflow otherwise. If the count is positive and finite, R171b can stop on reading the sign of the **leftmost** such literal on its reverse sweep. For a sign starting at raw position a counted from one, the total cost is n−a+2. The improvement can be arbitrarily large. If this count is zero the maximum ≤U can already be known by [R120a](cycle120.md). On overflow run R171b without stopping. An incorrect net count under reversals or an off-list width error under these hypotheses refutes this statement.

Use R120a's complete token events as a walk on token boundaries. Treat each whole literal as a larger interval. A forward sign or backward terminator begins a visit. Count strokes toward the opposite edge, subtracting on backtracking, with a sticky flag upon exceeding U. A return to the entering side cancels the visit. A complete crossing has the exact large/small flag since the maximum attained depth then equals the literal index. Add one on each large forward crossing and subtract one on each large backward crossing. The result counts the large literals to the left of the walk on the coarser boundaries, holding the entrance value inside a visit. Sticky overflow is sound because even a temporary count of C+1 requires that many different occurrences. The final wall count follows. This observer costs a polynomial factor in U+C. On the reverse sweep count strokes through U with overflow, decrementing the wall count on each large sign. When it reaches zero all unvisited names are small, and the partial maximum is already final. Accept on this same row. A word with a large literal near the right end and a long prefix of arbitrarily many small literals needs only this suffix.

**Scope and comparison.** For [E166b](../E/cycle166.md) outcome 1 on long listed words, t<Q(n−3) and D+2DC≤n give enough time for R171b. On any old success lost by using this measurement with a compatible verifying row, its physical first-scan time T necessarily satisfies T+n+2>Q(n). R171c strengthens that test when applicable. Neither verifies the candidate nor grants a physical first scan. Work contents are destroyed so a failed validation cannot resume the original computation. Compare [R19](cycle19.md) for a rewind per occurrence, [A167c](../A/cycle167.md) for an already known duration, and [Fischer, Meyer and Rosenberg, p. 50](https://people.csail.mit.edu/meyer/time-restricted-sequence-generation-jcss.pdf#page=1) for context on real-time generation. The parent fixed-clock speedup note §6 concerns a different padding argument. No speedup theorem is invoked. The next problem is to exclude late newly lost successes before committing the tapes. No internal witnessing result or PB ⇒ Many follows.

**Control.** Python 3 checks every full block and starting pair for w≤6, including abstract transitions beyond a given horizon. Expected R171 152526. It does not test compiled native rows.

```python
from itertools import product
checks=0
for w in range(1,7):
 for m in range(2**w):
  for r in range(m+1):
   for bits in product(range(2),repeat=w):
    a,b=m,r
    h,g=min(2*w,m),min(w,m-r)
    z=y=0
    reset=False
    for i,x in enumerate(bits,1):
     b=b+1 if x else 0
     y=y+1 if x else 0
     if not reset and x:
      inc=g==0
      g=max(0,g-1)
     else:
      reset=True
      inc=y>h
     assert inc==(b>a)
     z+=inc
     h=min(2*w,h+inc)
     a=max(a,b)
    d=min(2*w,m-r)
    ng=min(w,h-y) if reset else max(0,d-w)
    assert ng==min(w,a-b) and m+z==a
    assert b==(y if reset else r+w)
    checks+=1
print("R171",checks)
```
