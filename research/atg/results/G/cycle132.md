# G132 · Reusing dense blocks in the exact transfer

Cycle 132, G for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [full marked v1](../Z/cycle32.md), inclusive Q(n)=(n+2)² and any verifying answer. Proposed mathematical results. No separation premise. Compare [PI-141](../../proofs/restore130.md), [A129b](../A/cycle129.md), [G128a–c](cycle128.md), [X127b](../X/cycle127.md). The change is to obtain **both** dictionaries from a condition on the visible history alone, allowing a learned space of exceptions. Neither dictionary is advice.

## G132a · A local test for arbitrary ternary contents

For every valid q-state e, marked length m and unary k≥1 take L=1000w, w the least power of two making L≥max(100000,40 bitlength(m+k+2)). One may increase the absolute minimum if needed. Assume PI-141's phases, including synchronization on advance, but delete its first-work content restriction. Only successful positive runs need the promises below. Tape two advances into fresh blanks. We use the step count of advance alone, epoch boundaries at multiples of L, and aligned blocks of L positions starting at zero. Include the end of advance even when an epoch is incomplete.

At each such boundary examine any first-work block through the input right sentinel, including that sentinel block. Its record is the raw trits paired with the same input interval, endpoints and padding. Visits are maximal strings of advance scans of this block. Count only positive-length visits already started. A visit begins at an endpoint, with the first visit possibly the initial row at the origin. A visit completed by crossing out includes its departing action. Any final visit in the prefix can be regarded as partial if it has not departed.

On the sequence of completed visits in this block, delete loops whenever the entire resulting trit array agrees with an earlier one, including the initial blank array. Concretely start a stack with the blank array. Pop back to an earlier matching entry on a repetition and otherwise append the new array with the visit giving it. This leaves a chain of actual visits. Call the record **light** if the remaining number of visits is at most

    r = floor(L / (8 ceil(log₂(2q+2))))

and any current partial visit has lasted at most H=2^floor(L/16) steps. No duration bound is imposed on completed visits. This is measurable by scanning the supplied trace, without the compiler or any selector. The criterion can be strengthened by deleting cycles of a partial visit including the full local configuration and position, since only its final trits matter.

There is a polynomially constructed dictionary of all light records of size at most 3^(.38L). An omitted light record or excessive construction cost would refute the result.

**Proof.** Enumerate input factors and sentinel or padding possibilities, bounded by poly(L)·2^(L/3) from X127b's three-token continuation estimate. From blank trits replay at most r visits, specifying just the incoming state and endpoint each time, using a terminator for fewer visits. During a visit the local trits, synchronized position and state determine all future actions up to departure. The other scan is always fresh, the input determines clipping, the output cannot be read and nothing is changed here during outside steps. Departed state and outside histories are unnecessary. Equal arrays license the above deletions even if the deleted outgoing state was different, because the next incoming state is paid explicitly. There is no claim of a shorter feasible global run at this stage.

Simulate a completed visit until departure or until a loop is certified. The number of internal live configurations is ≤qL·3^L for fixed input, so this enumeration costs polynomial time in m+k even for large visits. Use an additional state, side and up to H steps for a partial visit, retaining every indicated prefix. Ignore a halt whose terminal trits will be discarded, or include its last write on that update. This gives at most

    poly(L)·(2q+2)·2^(L/3 + L/8 + L/16)

records. Since log₂ q ≤ L/40 this fits the stated bound at sufficiently large L. The program never receives a crossing list. It just tests the resulting actual arrays in a precomputed table.

## G132b · One adaptive basis for both dictionaries

Identify each work-one array of L trits, including blanks as zero, with a vector of 1000 coordinates over the field K of 3^w elements by taking successive chunks of w trits. Use one fixed field representation. For instance start at three elements and double the dimension by adjoining a square root of a nonsquare. Negation pairs nonzero elements with the same square in odd characteristic, so enumeration finds a nonsquare. The resulting quadratic quotient is a field by irreducibility. Use the coefficient basis recursively. All tables cost poly(3^w), hence polynomial in m+k.

Assume on each successful positive run that the matrix of trit arrays of all **nonlight** records at the designated boundaries has K-rank ≤240. Include all block indices together, omitting the immutable input component. The matrix and its span may vary arbitrarily with the actual input. The number of rows is unlimited. No rank restriction is made on light records. There is a uniform polynomial compiler giving PI-141's same output and verdict within

    .9999 t + 500(N+L+2) + y

on these successes, with original time t, input length N and output length y. In particular PB gives Many at Q for this class. A permitted run with a basis overflow, late decoding or overrun would refute it.

**Online learning.** Keep an initially empty ordered independent list of at most 240 vectors in the compiled control. An untouched pair uses its G132a code. When encoding a pair after an epoch, first try the light dictionary. A failure implies that some nonlight record is being encountered. If its trit vector is independent of the current list, append it. Reject on overflow. Otherwise the basis stays unchanged. For such a pair encode its coefficients, padded by zeros through 240 positions, and separately its actual input factor, including flags. Keep basis vectors forever. Earlier coefficient records remain valid after extension by independence and zero padding. Do not recompute the basis by replacing old vectors. The rank hypothesis suffices even though the compiler has no data about lightness beyond the dictionary lookup.

There are at most poly(L)·2^(L/3)·3^(.24L) coefficient and input combinations. Together with light records and untouched padding they fit in .46L trits for large L. Use one common fixed code for these **indices**, independent of the basis. Blank ordinary padding gets an all-blank code. The initial input and blank work are always light. No basis information is serialized. Its entire storage is 240L trits in the finite control.

**The advancing tape.** At a boundary a complete L-step epoch can scan at most two consecutive aligned visible blocks. Record their two old codes, their order, starting offset, initial live state, and number of steps, with absent neighbor and end flags. Choose the actual neighboring side if only one is visited besides the starting block. All visible actions of that epoch can be replayed given these records because the other scans are fresh. In particular this determines exactly the sequence of advancing writes. Pad a partial epoch with blanks. Reserve ordinary blank, uninitialized and origin cases separately. The second dictionary has at most

    poly(L)·q·3^(.92L)

possible indices. This fits in .95L trits, strictly within the .99L slot budget including flags. Decoding needs only the **current** basis, which still interprets all older records, and a precompiled finite calculation. No previous epoch need be replayed, since the two joint records use only the light dictionary or explicit coefficients. These second records are never used as joint records.

**Realization.** Use PI-141 with the unchanged slot widths and radius-three caches. At dispatch retain the old joint codes, simulate in control, encode the newly written second record from the old codes, then reencode changed joint blocks in a fixed order at the epoch end. Intermediate trits in an epoch never require codes. Only an epoch end or the switch requires such an encoding. On an advance halt one may directly finish printing and halt. Decoding inside the cache, first use in the writable return, and first conversion into final paired records all use the same retained basis. Arbitrary return edits and final modifications use PI-141's expanded storage, with no basis insertions after advance. The physical movement, parking, activation, virgin-ray rule, rewind and lazy paired final conversion of PI-141 are unchanged. The bounded-wandering return option there works as well, keeping the logical local configurations for its ray test independent of the code representation.

The basis and all scratch vectors use O(L) trits, though the constant and the resulting polynomial exponent are large. Each elementary transition of the compiled controller, including a lookup with both an incoming symbol and a basis update, can be tabulated by enumeration over all such finite configurations with legal defaults for inconsistent combinations. The 36 scan rows, both halt destinations and complete marked widths stay polynomial. No action of the native computation is needed for field arithmetic, dictionary search or entry collection. This follows from the charged table construction. The rate uses PI-141's full .99L slots, leaving the flag and restoration budgets unchanged.

Apply PI-141's tag and short blacklist **outside** this compiler. Supplied input includes the tag in every calculation. The logarithmic cutoff is still available, since L is chosen from the original m+k. If k distinct errors are not obtained, a transferred original success violates the trace hypotheses. PB supplies existence, a uniform FP first selector gives generation, and a PV₁-verified use would require internal proofs of the rank, replay and timing checks on supplied arrays. This argument is on paper.

**What a failed rank bound forces.** If the hypothesis fails on a supplied trace then one can extract 241 linearly independent first-work arrays, each with either a partial visit longer than H or a reduced chain containing more than r completed visits. The former alternative alone costs H+1 updates. Otherwise suppose the 241 rows occupy u distinct aligned spatial blocks. At least u(r+1) actual local updates are charged, by counting one update from each surviving completed visit at one row per occupied block. Different spatial blocks cannot share a scan. If all versions lie on the same block this does not give the product with 241. The test is effective in polynomial time on explicit traces via the stack and Gaussian elimination. It certifies a geometric obstruction, without a general saving from that many visits.

## G132c · A repeated dense region with every word reachable

For arbitrarily large permitted L and k=1 (also polynomial k in L), a single valid table meets G132b on every success yet realizes every possible L-trit vector at one aligned visible block, and every possible L-trit written word at each of L aligned second-tape blocks. Thus a **fixed** injective dictionary of width .99L for either set, with no decoding context, fails. The witness family can have unique satisfying assignments. An impossible scheduled alignment or a trace of rank above 240 would refute the example.

Choose w a sufficiently large power of two, L=1000w, and pad the live-state count to 2^(16w). Then the marked size m has bitlength 16w+O(log w). Hence 40 bitlength(m+k+2) lies strictly between 500w and 1000w and gives exactly the prescribed L. The input parameters are known to the constructing routine. The padding is charged in full.

Use the orientation bits of 2L consecutive name-one tautologies as in [G127b](cycle127.md). Store pairs modulo three at work-one positions L,…,2L−1 in 200 groups of 5w trits. For each group sweep with synchronized heads from zero to collect the group's 10w orientation bits and return to zero. Then travel to the target subinterval. Insert fewer than L stays before the group write so that its 5w consecutive writes start at a multiple of L completed advances. Return to zero. Preserve every other first trit. On premature right sentinel halt rejecting. Any schedule and phase counters require poly(L) choices, so poly(L)·2^(10w) live states suffice before padding. Even on off-format inputs following this schedule, at epoch boundaries the only possibly nonblank first block takes at most 200 nonzero versions. All others stay blank. The rank bound holds, independently of the membership test for light records.

Repeat L outward passages through that block and back to zero, again aligning the outward scans to full epochs by stays and preserving first-work data. Advance the second tape throughout, writing blanks except when copying each outward passage. Every copied block equals the chosen arbitrary vector, with a fixed absolute start for each copy. Use G128c's query after the data with a comparison of any trit of any copy. Freeze the visible heads and count down from the fresh blank to that address, emitting and halting on the comparison. The schedule costs O(L²) including the reverse trip. All queries fit polynomial counters. Add a unit forcing the comparison and enough padding for the inclusive deadline, as in G128c. The unit is not read. No second-tape observation in advance occurs except on virgin blanks.

This addresses reuse by a per-run learned space. The cost is exponential in L with a fixed constant, charged to polynomial marked size. An arbitrary collection of independently prepared long blocks can have full rank. Indeed G128c using a region much longer than L and many independent words has no a priori small-rank guarantee. The next test is whether a rank overflow can be charged to enough **nonoverlapping** paid passages to recover time, or bypassed by dropping obsolete basis vectors while safely retaining every second record. Neither unrestricted PB ⇒ Many nor either independence objective follows.

**Reproduction.** Python 3 checks small coefficient records under basis extension and exact rate margins. No full compiler or finite-field extension is implemented here.

```python
from itertools import product
n=0
for dim in (2,3):
    vec=list(product(range(3),repeat=dim))
    for x,y in product(vec,repeat=2):
        def lin(a,b):
            return tuple((a*u+b*v)%3 for u,v in zip(x,y))
        if len({lin(a,b) for a in range(3) for b in range(3)})!=9:
            continue
        for a in range(3):
            assert lin(a,0)==tuple(a*u%3 for u in x)
            n+=1
assert 2**(1000+375+188+75) < 3**1140
assert 2**1000 < 3**660
assert 2**25 < 3**30
print("G132",n)
```

Expected G132 2016. The rank criterion and extension argument use finite linear algebra directly. Compare the crossing-sequence source in G128a. No novelty priority claim.
