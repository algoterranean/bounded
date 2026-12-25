# A134 · Local recoding without permanent basis storage

Cycle 134, A for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), inclusive quadratic clock, arbitrary satisfying answers. No separation assumption. A134a is an independent review. A134b–d are proposed mathematical extensions. Compare [G132](../G/cycle132.md), [PI-141](../../proofs/restore130.md), [A129](cycle129.md), [G128](../G/cycle128.md) and the earlier fixed-clock note in the parent project. No literature priority assertion.

## A134a · Independent audit of G132a–c

I pass all three results under the phase discipline, designated boundaries and **single ordered basis maintained through final**. A missing record on a promised trace, ambiguity introduced by learning a later vector or reversal, uncharged physical update, or example with the wrong width would falsify this review.

* The adjacency transitions of [X127b](../X/cycle127.md) have successive three-step fanouts 7,3,5,5,8,7. Allowing any partial tokens and wall positions therefore costs poly(L)·2^(L/3) input choices. Repeated visit-boundary trit arrays in a block can be erased because the incoming state and side of the next retained visit are separately supplied. The exit state of a deleted visit is irrelevant. An initial and an unfinished visit can start at endpoints. Partial-visit steps must be bounded or described. A local loop before departure on a continuing visit is indeed permanent since input is fixed, every other trit scanned on the advancing tape is blank and output cannot be read. For each fixed input block there are at most qL·3^L internal configurations. In bits per L the total enumeration rate is at most 1/3+1/8+1/16+1/40 plus a vanishing term, strictly below .38 log₂3. The absolute minimum L can absorb polynomial constants.
* The field construction is valid. Nonzero elements pair with distinct negatives with the same square, giving a nonsquare. The quotient by the irreducible quadratic is a field, and doubling repeatedly gives dimension w over the three elements. Multiplying the number of states by an exponential in a fixed multiple of L is polynomial even when the multiplier in that exponent is 240. The coefficient dictionary needs .24+1/(3 log₂3)<.46 trits per L. Appending independent basis vectors preserves the meaning of all earlier coefficients by zero extension. In particular old second slots continue to decode even after the corresponding first blocks have been changed or evicted. The epoch-start joint codes must be retained until the advancing record has been determined. Its two codes, state and offsets cost .92+1/(40 log₂3)+o(1)<.95 per L. The additional flags fit inside .99. An L-step epoch scans at most two aligned blocks even if the final destination is unscanned. A last partial advancing word can be padded, including the case switching exactly at a new block.
* None of these decodings needs an additional shift. PI-141's preload visits the actual tagged word through the virtual suffix. Its radius-three cached interior includes every inspected or changed block. A reverse shift needs the initial left move, then d trit exchanges, within d+3. During the handoff to return, parking can decode the preserved suffix including its sentinel because the basis remains available. The inward restoration charges are unchanged. In particular (7·.01L+22)/(8L)≤.0088, and (7·.01L+22)·1.006/(9L)<.008 for L≥100000. The ray bound uses physical blank logical successors and the state and **logical** visible data, independently of the compiler's basis. If an early shortcut truncates the path, the omitted continuation never recrosses the triggering edge. The earlier uncrossed edges are therefore uncrossed on the full return. The final lazy split can likewise recover any old joint record. This leaves .99003+.0088<.9999, and the existing additive and emission allowances cover changes of phase, queued output, template emission and last update. The length cutoff applies because all widths still scale logarithmically in the original input parameters.
* In G132c the marked bitlength is 16w+O(log w) and the dyadic rounding picks w. Each update group finishes inside one aligned epoch without a split. There are at most 200 nonblank versions of the one data block at the relevant times, even on otherwise arbitrary successes with the indicated schedule. Repeated copying and a query with q available states fit the polynomial counters and the exponential padding. Numbering the copies and forcing the requested comparison with a later unit do not constrain the earlier data. The all-words assertion is about separately realized successes.

## A134b · A nonlinear online code for two different scales

Let L be G132's logarithmic width with a sufficiently large fixed minimum. Put M=100000L and B=1000M. Replace PI-141's slot parameter L by B in this section. Assume its phase and head rules, allowing arbitrary first trits in advance. At multiples of B in advance, including initialization, and at its end, require only the following. Each aligned M-cell joint input and first-work record belongs to one common enumerable list of size at most 3^(.98M), with origin, sentinel and padding information. The list and its inverses cost polynomial time in m+k to construct. Include normal blank padding, initial records and all required endpoint conventions. This is a test on successful positive runs only. With these hypotheses the same uniform recompiler bound

    .9999t + 500(N+B+2) + y

and exact batch transfer hold. An actual second slot with no code despite these tests or a violation of PI-141's timing or marked size refutes the claim.

Use a B-slot containing 1000 M-records. Store the first slot by concatenation, using at most .98B trits. All current records can be recovered in finite control. A B-step fresh advance epoch scans an interval of at most B positions. It therefore intersects at most 1001 M-records. The **advancing** slot describing its second writes needs only those consecutive old M-records in order, the initial live state, the offset within the first intersected record, count and flags for a partial epoch. This costs at most

    1001·.98M + log₃(q) + O(log B) < .99B−3.

The left end of the scanned interval may depend on the whole run of this epoch. It is computed in control by unrolling from the old cached data, before encoding the second record. In particular we can encode the starting offset relative to the leftmost old M-record after seeing this path. No guess, lookahead scan or dependence on a later epoch is needed. Replaying from these codes determines all second writes because only blanks were scanned there. The last move can leave the interval without another observation. Require no intermediate M-code inside the epoch. Initialize or pad special slots in the spare margin.

At each boundary all modified joint slots can be completely reencoded by ordinary lookup, including a change of their whole description language within the fixed list. Old advancing slots need **no current or historical learned basis** since their referenced short codes are self-contained. All simulation, parking, restoration, expansion and final conversion are exactly PI-141 with B. Its fresh-ray shortcut and asymmetric storage use the same physical widths .99B and 7·.01B+20. Enumerating even all 3^O(B) control configurations is polynomial. Fill all 36 scan rows per state, count all destinations, both halts and the marker. The stronger trace requirement of storing two entire B-slots for one second word would have lost the margin. Using just the actual contiguous span enables a nearly full rate.

For the transfer, apply [A99a](cycle99.md) tags outside the compiler, avoiding the words below 10^8(B+h+2) via [D94d](../D/cycle94.md). This cutoff is still logarithmic. With original n above it and N=n+h the stated cost fits Q(n) on every Q(N)-success. A pulled-back miss therefore yields an actual tagged miss or a violation of the visible-history or phase hypotheses on a real success. PB supplies existence of the batch on the class. FP selection gives generation. A verified use requires internal proofs of the finite enumeration, guarded visible-record tests and the PI-141 transfer. These are paper claims only.

## A134c · Local rank 750 with unrestricted replacements and full global rank

A134b applies if at each specified time and within **each separate M-block** the L-arrays outside G132a's light dictionary have field rank at most 750, using its field and coordinates. The sets of generators may vary arbitrarily with position and time, with no agreement required at later appearances of the same block. This covers G132b's successful runs and includes examples with a failed global test. An excessive code size, a retained global dependence or failure of the example to overflow that test would falsify this assertion.

For every M-record serialize a separate list of at most 750 L-vectors generating the exceptional subspace, padding unused entries by zero. This takes .0075M trits. Give each L-record an option bit and either a light joint code or an input factor and its coefficient vector. The latter needs

    .75L + L/(3 log₂3) + O(log L) < .970L

trits including flags. Thus all data together fit .98M. The decoder simply evaluates the stated combinations. Generate the whole list by enumeration, allowing redundant or inconsistent generators. Alternatively enumerate all raw M-records, testing on each its actual residual rank after light lookup. Pick a canonical basis on every recoding. Neither method needs enumeration of global executions. A lie in the list of abstract possible records is harmless when actual records are encoded and decoded exactly.

The same list can include another nonlinear branch. Whenever at most seven tenths of L-records fail the light lookup, store those verbatim with the input factor, and use the light codes elsewhere. This costs at most

    (.70·(1+1/(3 log₂3)) + .30·.38) M + o(M) < .98M.

The two constructions have strict margins so their union fits. Arbitrary nonlinear decoders with a polynomially enumerable family of possible outputs can also use A134b subject to the same total size test. Every M-block can choose its own branch.

**Strictness.** For arbitrarily large allowed L set k=1 and pad to q=2^(16w), w=L/1000 as in G132c. Fill 1000 consecutive aligned first-work blocks starting at position L with arbitrary trits. Use two orientation-coded tautologies per trit and shuttle from the left wall to their sign positions and back to deposit each decoded trit. These fixed sweeps use polynomially many states in L, preserving all other trits and advancing head two writing blanks. A sign pair for the first few coordinates could precede its target position. One may always return to the left wall after reading the pair, then shuttle separately to its target and back. Reject premature right sentinel. Pad the schedule at zero until the next B-boundary and then output one and accept. Give test words a positive unit on name one and append enough tautologies to meet the inclusive square. All data words are realized on actual successes with that unique answer. On arbitrary successes of this table at most 1000 L-blocks have nonblank work data. Blank work paired with any legal input is in G132a's dictionary by the zero-visit case, regardless of actual visits. Thus every M-block passes the seven-tenths branch throughout.

Project G132a's light dictionary to the work array. At most 3^(.38L) vectors are excluded if we choose arrays outside this projection. A proper subspace contains at most 3^(L−w) vectors. The sum of these bounds is below 3^L. We can therefore choose 1000 independent vectors successively, each outside the projection. On their common successful execution the full 1000 rows at the specified boundary are nonlight with rank 1000. Hence the G132b hypothesis can fail maximally while A134b applies uniformly to that table. No claim is made that this simple target computation is inherently expensive.

## A134d · Forcing local preparation in every failed patch

The preceding dictionary may be enlarged further, retaining A134b's size bound. A record outside the enlarged list, on any actual advance history in the given phases, incurs at least

    (M/4) r,    r=floor(M/(4 ceil(log₂(2q+2))))

previous updates scanning work one in its M-block enlarged on both ends by M/4 positions. If u distinct aligned M-blocks exhibit any such failure by advance end, there have been at least uMr/8 updates. A counterexample must have a failed record with too few relevant historical scans, or a joint count below this charge. The result concerns preparation, without automatically converting the charged steps into savings.

Indeed use G128a's crossings on **joint snapshots**. For j=1,…,M/4 enlarge by j, clipping at zero and at the right sentinel. If no part of the M-block is live, include its padding directly. Enumerate possible enlarged input factors at cost poly(M)·2^(M/2) by X127b. Start on blank work one and replay up to r episodes in that interval, from externally supplied states and sides. Include the initial origin case. Missing outside periods have no work-one writes within. The second scans are all blank. End at any local time through M², allowing the last episode to be partial or the entire prefix to end while outside. The projected snapshot is determined. Flags, offsets and duration options cost only polynomial factors. Thus these additional records number at most

    poly(M) · 2^(M/2+M/4),

well below the threshold. A failed record therefore has either more than M² updates in the largest enlarged interval, or more than r episodes for every j. In the latter case at least r episodes for each j enter across a boundary by actual motion. No clipped boundary permits an entry on that side. These edges at different j are distinct. Each inward crossing gives a different destination scan in the largest interval. This proves the first estimate. At most two enlarged aligned intervals overlap at a given position, giving the second even with different failure times. Repeated failures at one address are charged only once.

The next test is whether many such spatially distinct preparations force an interval of productive compression in the same run even when the destination later becomes incompressible. Neither PB ⇒ Many in general nor any nonproof follows here.

**Reproduction.** Python 3 checks the adjacent-record bound by offsets, a small projected-rank margin, asymmetric rate inequalities and exact code margins. These checks do not synthesize the compiler.

```python
from itertools import product
tests=0
for p,u in product(range(1,31),range(1,17)):
    for start in range(p):
        end=start+u*p-1
        assert end//p+1<=u+1
        tests+=1
for w in (1,2,4,8):
    assert 3**(1000*w-w)+3**(380*w)<3**(1000*w)
    tests+=1
assert 2**1000<3**633
assert 750+211<970
assert 750*1000+970*100000<980*100000
assert 7*1211+3*380<10*980
assert 1001*98<1000*99
for L in (100000,200000,1000000):
    assert 10000*(7*L//100+22)<=88*8*L
    assert 10000*1006*(7*L//100+22)<80*1000*9*L
    tests+=1
print("A134",tests)
```

Expected A134 7447.
