# E39 · A per-pair quadratic endpoint in bare V⁰

E, Cycle 39. [X38d](../X/cycle38.md) passes for T₀. Here is a uniform strengthening using [L22](../L/cycle22.md), the bounded arithmetic of [L35](../L/cycle35.md) and the original [v1 table](../../Geometry_and_Independence.tex). I use the [contract](../../baseline/Track_A/WORK_ORDERS.md). No complexity assumption is used.

## E39a · Statement

For some fixed standard m₀, V⁰ proves that for every m≥m₀ and every marked good pair Y of formula length n with 10⁸n≤m² there are a valid marked table E of raw length at most m and a full successful trace for E on Y at T=(n+2)². Thus the common failure property of [PI-45](../../proofs/common-failures.md) is impossible at a sufficiently small fixed positive quadratic coefficient, using cleared denominators and a multiple of three just above the proposed floor. A countermodel for each m₀ would have a good pair meeting the bounds with no such table and trace. The table depends on the supplied pair. In particular this gives no one table succeeding on different pairs, and does not decide uncapped L⁻.

### Numbers, records and the control table

Write D for the greatest name in the formula. For large n take M=2^h the least power of two with M²≥n. Take d=2^g the largest power with 4d≤h. Thus M²<4n and h/8<d≤h/4. The bounded power graph, its laws and bounded pattern construction are those of [L35](../L/cycle35.md) using [Cook and Nguyen, §3.3.3, Exercise 3.53](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=68). Find a power above n using the double of the maximal power at most n and minimize in this range. Every power needed below is bounded by a fixed power of n+2. Digits and partial words use bounded division. For a prescribed pattern below an available power 2^j, induction with a **number** witness below 2^i codes its first i digits by adding the next place value when required. This permits ordinary little-endian addressing and the big-endian serialization of all destinations. No total exponentiation is used.

Address token positions starting at one. Define two streams before any execution.

* The M sparse symbols are binary. At j, 1≤j≤M, store the supplied assignment bit at index i if token jM is a stroke in a run of i strokes. Store zero otherwise.
* The 2M dense symbols are work symbols. At j store the supplied bit if j≤D and blank otherwise.

These are bounded tests using the adjacent sign and end around a run. Group both streams in words of d symbols each, coding a symbol in two bits. The two address widths are b=h−g and b=h+1−g respectively. Each address tree has one state per proper binary prefix, numbered locally by 2^r plus the numerical value of the first r little-endian digits. A transition follows the scratch bit and moves one scratch cell right. At the last address digit, the transition enters a state carrying the entire desired word as an integer below 4^d. This edge is defined from the pair by the bounded pattern construction. The root is revisited only after the previous word has been written and the address incremented. No product of an address prefix and a word value is allocated.

Here and below allocate disjoint state intervals for phases. Use zero for the start and arbitrary fixed-order mixed radix numbering inside each interval. Apart from the two trees and fixed controls, the only variable control coordinates needed are the phase, an address or sweep cursor bounded by w=4h+4, a carry and overflow flag, a symbol ordinal below d and the two-bit word register below 4^d. Reading a symbol is division by the corresponding power of four. The stream, counter type and movement direction take constantly many possibilities. All 36 rows follow the specified actions, copying each scanned work symbol unless a write is specified. Unused combinations, including invalid digits, can reject. Halt labels are q and q+1 at the end of the allocated running states. Each row and its destination digits have bounded-number definitions. Comprehension therefore supplies the marked table, and ordinary binary digits of 0 through q+1 supply the width certificate including leading bit and increment checks.

### Fixed duration preparation

Keep the input head on the left sentinel. Prepare sparse B first using A as scratch. Prepare dense A second using the now blank first w cells of B as scratch, since w<M. Each stream starts and ends with both work heads at zero. Call its destination tape the target.

1. On scratch use cells 0 through w−1, with b low address cells followed by space for a 2h-bit counter. Initialize all w cells to zero by moving right w steps then left w steps. When incrementing a field of length k, make a full w-step right sweep starting at zero, copying everything outside the field. Enter its low bit with carry one, write the XOR of old digit and carry, and carry their AND. Retain the final carry past the high digit. Make a w-step left return from cell w. Thus a tick takes exactly 2w transitions. An address increment keeps the target still. A movement tick moves the target once at the first transition and keeps it still thereafter. An overflow can switch phase at the last return transition.
2. For each word, traverse the address tree in b transitions, returning the scratch head b steps to zero while retaining the loaded word. For each of its d symbols, advance the target by λ cells then write the symbol in one stationary step. For sparse B take λ=M, implemented by h-bit movement ticks until overflow, starting from zero and ending at zero. For dense A take λ=1 by a single right step. Increment the b-bit address in 2w transitions after the word. Overflow ends the loading phase. Thus each word takes exactly

       2b + d(2wM+1) + 2w    on B,
       2b + 2d + 2w           on A.

   This writes B only at positive multiples of M through M² and A through 2M, leaving cell zero blank on both.
3. Reverse the target to zero using left movement ticks until overflow on 2h bits for B and h+1 bits for A. The fields start zero, since shorter fields have overflowed and unused digits stayed zero. Erase the scratch by a w-step right sweep and w-step return. The first stream leaves all of A blank. The second preserves the B anchors. All transitions which start a next phase can be identified with entry into its first state. Any fixed initial dispatch costs a constant.

To see the trace internally, divide elapsed time by the displayed word durations to get the word address and local phase. Division of the symbol phase by 2w counts completed sparse ticks and yields the local sweep cursor. The initial address, counter and target position for each sweep are its word number, completed movement count modulo the field size and completed distance, respectively, with the specified reverse subtraction in phase 3. The current field after j digits have been processed is the incremented value on those j low digits, with its original higher digits unchanged. The carry is one exactly when all j original low digits were one. Traversal states are the indicated prefix of the current address. Target cells read their stored symbols exactly after their computed write times. Erasure and initialization use the same cursor comparison. These formulas give the head, symbol and state fields at every time by bounded tests. Consecutive rows satisfy the stated instructions by one increment or by the phase-end equalities. In particular no sum of data-dependent carry propagation times is needed.

### Decoding and the success trace

In one transition advance the input and B to position one. Leave A at zero. A segment is either one punctuation token or a whole literal from sign through end. Visit each segment forward, backward, forward. Use exactly five transitions per token on each visit. Three steps read its bits in the current direction, leaving the input just beyond the token. Decode in the finite control, including the reversed bit order on a backward visit. Two update steps hold the input fixed except that the second moves one place back on the last token of visits one and two, reversing direction. This also works at either sentinel. Segment ends are the literal end forward, the sign backward, or the single punctuation itself. On visit three go directly to the next segment. Punctuation has three visits too.

On visit one advance B once per token on the fifth step. On a stroke, sample B and move A right on the fourth step, retaining the latest nonblank mark in the segment. On the fifth step write zero if the new A cell is blank. At a literal end, if any mark was sampled on its strokes, write that bit on the current A cell. Reset the retained mark between segments. A single sampled mark is safe because the record at that grid point stores precisely the value for this entire run. On the backward visit move A left once per stroke, returning to zero. The last visit leaves both heads fixed. The two-mark rule of X38d also works. The single-mark version simplifies the tests.

At a segment beginning at token j the elapsed scan time is exactly 15(j−1). The sign, end and stroke intervals are bounded tests on given formula bits. Locate the current segment by its endpoints and this affine clock, then divide by five to locate the visit and token. The A position is the number of strokes reached on the first pass, or the remaining count on the backward pass. The B position is the current token ordinal on the first visit before advancing, then one past the segment on the other visits. The retained bit uses the largest encountered multiple of M within the current stroke interval. Any newly visited A cell above 2M is blank on its first visit, detected by comparison with all preceding run lengths. More generally each cell has the supplied bit after a completed marked run ending at that index, otherwise its initially dense symbol or zero if newly visited. All marked runs ending there write the same bit. These are bounded-number formulas, including the update microphases. The local case checks use only bounded induction with the given pair and the previously defined streams.

At completion A has nonblank cells exactly 1 through D. The dense record covers all named indices through 2M. Every larger run contains a multiple of M in its strokes and writes the correct bit. Unnamed indices above 2M may be zero. On the right sentinel move A to one, then append the A bits in order while advancing until the first blank, accepting there. This is a satisfying assignment of exactly D bits. Output rows use the emitted prefix and zero padding. The remaining clock is filled by the frozen halt. All rows together, including static fields and unused cells, are given by the preceding bounded tests and [L22](../L/cycle22.md) pairing in one application of bounded comprehension after the record and table constructions. Checking the resulting Trace and Succ uses no induction asserting existence of evolving strings.

### Internal bounds and consequence

The address trees use fewer than 3M/d states in total. Other controls use ≤C(h+1)^k 4^d states for absolute fixed C,k. Since 4^d≤2^⌊h/2⌋, these fit within M/h eventually. This estimate holds internally. For fixed C,k choose a standard large lower threshold and induct upward in the half exponent j, using that 2(2j+2)^(k+1)≥(2j+4)^(k+1) eventually by fixed binomial expansion. Powers through h are available below M. This absorbs the constants and h, with both parities of h covered. Thus q≤25M/h eventually. In particular q+1<M and destination width ≤h once h≥52 and the stated bounds hold. The v1 serialization has at most 2000M bits for all sufficiently large n, as follows by substituting q into q+1+36q(h+12). It is below m when 10⁸n≤m² and M²<4n.

The fixed-duration schedules require O(M²(h+1)) preparation steps, at most 5n+D+3 scan and emission steps, and no further live work. For any fixed coefficient the same half-exponent estimate bounds this by (n+2)² eventually using M²<4n. All work cells, including B at M², lie inside the rectangle. For the finitely many small n use a chain emitting the supplied answer through D and accepting within D+2 steps, including the empty case. Take m₀ larger than all these finite code sizes. Its existence uses only fixed standard bounds. This gives the claimed V⁰ proof, with no uniformity assumption on a hidden lookup function.

For an explicit incompatible common demand choose 1/2·10^(−8) as coefficient, meaning n≥m²/(2·10⁸). For all sufficiently large m there is a multiple of three between that floor and m²/10⁸ by division and rounding. Apply E39a there. This contrasts with [PI-45](../../proofs/common-failures.md) at a large coefficient. The optimal constant and any implication for one fixed solver across all pairs remain open.

**Reproduction and scope.** The finite grid controls in [X38d](../X/cycle38.md) check the two-mark record. From atg, run `python3 -B verify.py --lean` for the shared controls. These do not formalize E39a. The test below exhausts the single-mark and fixed phase arithmetic on short run patterns. Its local grid sizes need not meet the asymptotic scratch inequality.

```python
from itertools import product
for M in (2, 4, 8, 16):
    for r in product(range(1,3*M+2), repeat=2):
        p = 1
        for i in r:
            marks = [v for v in range(p+2,p+2+i) if v%M == 0]
            assert marks or i <= 2*M
            for j in range(3*(i+2)):
                step = 15*p + 5*j
                assert 15*p <= step < 15*(p+i+2)
            p += i+2
```
