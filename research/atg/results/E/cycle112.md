# E112 · Saturation at the inclusive last bit on the periodic family

E, Cycle 112. Independent paper audit and proposed counterexample to a combination strategy. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full v1, ordinary hidden work walls, all satisfying assignments allowed, Q(N)=(N+2)². No separation premise.

## E112a · Audit of [PI-126](../../proofs/path111.md)

I pass the bound and the guarded transfer. At dispatch a logical head can first meet distance B, never cross it unseen. The work cursor action depends only on its displacement and its cut orientation, so one trit exchange per work tape suffices on that same transition. If the final update halts, no later cursor position is needed. With a stationary input symbol the finite process until the event sees only the cached trits. The work wall is known in this process because a virtual head probing zero lies within B of its cursor. The [PI-125](../../proofs/unit110.md) test at a suspected multiple restores the trit at its starting cell in either case. Each tape's total travel between the successive probes or the initial record is at least M/2 for each new test, summing distinct parts of its regular trajectory. The test walk itself never counts towards that distance.

For a dispatch pulled off the right end on an input event, emission or halt, all its logical updates may be left uncovered. Otherwise choose the cursor attaining the threshold. In its last uninterrupted stretch of r moves with that sign the signed lag starts at most zero and ends at B−1. Thus the signed displacement is at least r+B−1. Charging this interval by its absolute displacement less B−1 pays **all** its dispatches, irrespective of earlier simultaneous events inside the stretch. The recurrence maximizes over this particular partition too. Physical probes cannot appear as extra logical boundaries. This gives the stated inequality including its survivor strictness, with an explicit backward scan and bounded induction on supplied arrays. A failed trit restoration or a trace with excess dispatch cost would refute the corresponding verification.

## E112b · Audit of [D111a,b](../D/cycle111.md)

I pass both statements. The [D110](../D/cycle110.md) layout uses at most 126t²+120t raw bits by bounding every name by 3t. Every long emitting visit contributing l prefix bits begins with a cyclic rotation of A XOR B. Recording this from arbitrary near starts therefore suffices. Whole local histories do not need prediction. At most 2PM(N+2)l pairs are marked by the two tables of starts. For t≥1024² use N+2≤202t² and l≤√t. The fraction is ≤404/1024<1/2. For the crossing test a repeated near successor at a fixed cut side reproduces the same future transitions until halt or departure, contradicting determinism. This needs deterministic departure, including at the live successor before the first refill. The separate refill summary can indeed store the interval length, offset, two flags and trits on each tape. A rightward crossing beyond a known frontier is supplied by a fresh blank, whereas an exit into previously visited but absent data ends that near phase. A departing emission is included in the old visit. Explicit array marking and first surviving selection justify the T claim, with no surjection scheme. A missing local visit in the enumeration or a refill depending on the new observation before the departure action would invalidate the stated application.

## E112c · Simultaneous saturation with no useless advancing work head

Fix the D110 clause order as follows. Print x-units in order, the four XOR clauses for each index, then y-units in order. One fixed valid native table e succeeds for **every** t≥2 and every x,y in this layout. It also succeeds if any number of [A99](../A/cycle99.md) tags are appended. Let N be its actual input length. It emits its last required bit and accepts precisely on update Q(N). Almost all its transport cost is charged even by taking the empty family of intervals in PI-126. Both work tapes are used, and neither travels beyond N+1. Consequently neither D111's trouble with far phases nor its refill test guarantees a useful transport deficit on successful tested words.

**The clock.** A pass takes N+1 steps, moving off one sentinel and arriving on the other. Use N+3 such passes. The next update scans the final sentinel and halts. Exactly

    (N+3)(N+1)+1 = Q(N)

updates occur. Tape one marks its origin by writing a one on the first step. It moves right on all steps of pass one, preserving all other trits as blanks. For each subsequent pass the departure step checks that tape. On a blank, move left once. On seeing the mark, stay and announce the last pass. In the interior of these passes the work head stays fixed. Pass two starts at work position N+1, and the N+2 subsequent-pass starts run from N+1 down through zero. The announcement therefore has exactly the required timing. The input reverses directly at each departure without any stationary update until the final halt.

**The answer.** Tape two reserves cell zero as a blank and starts the first pass moving right to cell one. On every x-unit in pass one write its binary value at the current position and move right. Unit status and sign are known on the third raw bit of the closing token by finite-state parsing, counting literals up to two. Stop storing at the first nonunit. On pass two move left initially from the blank beyond those bits, continue through them until the reserved blank, and move right once to the first bit. There is room since t+2<N+1. Hold this position until pass three reaches the y-units. For each of them emit the XOR with the corresponding stored bit and step right. Ignore appended nonunits, including tags. During pass five copy the first sign value of each unit, in order, with one pending bit. On each later unit emit the pending one and replace it. Ignore all nonunits. Thus the emitted sequence is z followed by x and all but the last y bit. Store this bit in the finite control until the marked last pass ends, then emit it on the accepting step. The parser can ignore the scanned data on even passes, distinguishing passes through five by fixed control. All actions use one row per step and all unneeded rows may be filled legally. No timer bound or promise check is supplied to e.

**Joint check.** V≥Q(N)−1 since every pass update changes input position. For any fixed parameters of D111 (including its combined-controller choice), use the t determined there on this fixed e and unary k. Both deterministic tests therefore have only successful survivors in this family. Work head one spends at least (N+1−D)(N+1) steps at distance ≥D behind its maximum by the descent after the first pass, for D≤N+1. In the moving-cache test, once its descent begins, at most D distinct positions can be read before each next refill. This yields at least floor((N+1)/D)−1 requests for tape one alone. The positional costs do not supply the desired clock savings even on the computations with those many requests. On the other hand a compiler that analyzed this particular table could emit the pending bit at the end of pass five, dropping the counter altogether. Thus this refutes a universal inference from these two successful-path tests to a requisite PI-126 deficit. It does not refute PB ⇒ Many. No guarantee is sought for this e on other SAT instances, and no claim is made about arbitrary reorderings of the XOR family.

Compare [X109](../X/cycle109.md)'s timed service issue and the parent repository fixed-clock speedup note §4. The present obstruction is an ordinary legal SAT execution on the tested family. It is elementary, with no priority claim. Next seek a recompiler that recognizes control delays even when the horizon and movements depend on input length.

### Reproduction

Python 3. This checks the pass clock and descent positions on small values, separately from syntax. The native parser and guarded proof arguments remain mathematical.

```python
count=0
for n in range(3,160):
    pos=n+1
    moves=n+1
    while True:
        last=pos==0
        if not last:
            pos-=1
        moves+=n+1
        if last:
            break
    assert moves+1==(n+2)**2
    count+=1
print("E112",count)
```

Expected E112 157.
