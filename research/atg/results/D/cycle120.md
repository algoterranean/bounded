# D120 · Skip returns to the origin without testing the work wall

D, Cycle 120, for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Marked [v1](../Z/cycle32.md), Q(n)=(n+2)² inclusive, every satisfying assignment. No separation assumption.

## D120a · Independent audits

I pass [G119a,b](../G/cycle119.md) and [X119a–c](../X/cycle119.md). A mismatched clock, delayed halt, or additional error on the specified fragment refutes the corresponding review.

* With C=3B+51, d=ceil((1−η)j) is affordable because C^(−1/r)≥1−η. An additional tagged f error beyond the common list gives a batch via the upper guard. Otherwise the two suffix columns have 2d distinct entries and at most j genuine misses between them. Even if the late entries concentrate two per row, the stated lower bound follows. In G119b an early output conflicts with the opposite units at every deadline. The empty-word test may park at position one until equality without consulting the virtual suffix prematurely. The shift of 24 exchanges exactly one clock level. For r=14 the strict price comparison holds, with no downward contradiction at the top. The separate cap progression requires C^a polynomial, which follows from the bound on 2^a.
* X119's first three updates reach data position one on nonempty words. The binary count uses one move from the blank origin, b moves through the old digits, one return move at the first blank and b further moves back to the origin. If the old count has b bits, b≤i−1 at phase i. This fits the 2i excursion. A new high bit is written on the turning move. The extra pair is paid back at the very next data position if one exists. The sum through length n is n²+4n+3 updates before the sentinel transition, plus two exactly on F. Its unconstrained bit can be contradicted by an extension, so a successful replacement preserving the other positive successes has to reach the sentinel sooner. The example allows failures outside the single-name fragment. Its guard audit uses [PI-118](../../proofs/unknown95.md)'s stopped-query family. The exact separation cost depends polynomially on the bit width of the recorded differences, with only one weighted residue needed for the moments.

## D120b · A permanent interior marker

Fix a positive integer c. On any valid e of marked length m and positive unary k put B=c·bitlength(m+k+2). Suppose all work-one writes use just blank and one other trit. In fact it suffices that this holds on ordinary computations from blank tapes. There is an FP recompiler preserving the verdict and answer of every halting computation with duration bounded by

    t − (2B−1)u.

Here u counts disjoint 2B-transition excursions accepted by the following greedy test. During the initial part of the computation where the work-one head and input move identically, before the first right-sentinel scan, require a simultaneous scan of input data position B and work-one position B. Predict 2B steps. The heads must move left B times and right B times in synchrony. No output or halt is allowed and work two must stay throughout. Require the final trits of work one strictly below B to equal their values on entry, allowing arbitrary intermediate writes within the alphabet premise. If the test passes take the entire interval, otherwise advance one step. End testing on the first disagreement in prescribed movements or the first right-sentinel scan. A lost successful output, an increase of time or a superpolynomial state count would refute this construction.

**Representation.** Keep an exact position through the first arrival at B using the synchronized movements, clipping at the shared origin. Remember all read input bits below B and work-one trits there. On arrival at B all lower positions have been visited. Mark work-one position B permanently using the available third trit, holding its actual logical trit in control. This consumes no setup move. On first arrival decide on the actual scan, then write the marker on this same transition regardless of the logical write. On a compressed excursion write the marker on its single physical step. On later marker scans the logical symbol is supplied from control. Even after testing ceases maintain this rule. Work two always uses the ordinary alphabet.

When leaving the marker left during normal execution, follow the exact position through the lower region and keep its work cache up to date. A departure to the right enters an exterior mode until the marker is seen again. This needs no knowledge of distance on a long exterior excursion. Stays at the marker preserve its representation. If testing ends before marking, direct simulation suffices. A syntactic alphabet restriction is decidable by table scan. For the semantic version only the guarded preservation assertion is needed on runs meeting that restriction.

**Dispatch.** On a tested scan all relevant symbols are available. Use the known left sentinel, current input bit and stored lower bits. Simulate the excursion in the construction of the row. At a pass stay at B, replace the logical marker trit in control, write the final work-two trit under its stationary head, and enter the determined ending state. All lower cells agree by test. At failure dispatch the original transition immediately. By induction every live boundary represents the same logical configuration, including the unobserved exterior tapes. Ordinary halts emit exactly as specified, even on the last update. The cache and simulation data use O(B) trits and bits plus finite flags, counters and the simulated state. Each of the polynomially many rows costs O(B) simulated updates and polynomial addressing time. Charge all 36 rows per state and shifted halts at the resulting destination width. The guarded trace check uses induction on supplied boundaries and per-cell agreement, as in [PI-89](../../proofs/induction65.md).

## D120c · A linear-logarithmic saving on X119b

On the given X119b family take the usual blank and one marker value on tape one. For every phase i≥2B+24, the inward leg crosses B after the work-two count has returned to the blank origin. Indeed 2(bitlength(i−1)+1)≤i/2 for i≥24. The inward and outward legs through zero change no lower work-one cell, and there are no emissions. Thus each such phase saves 2B−1 updates independently of the actual distance to i or the payload. When i>B the marker at i is untouched by this shortcut. The clock gave a delay of two on F. For c=100, h=24+9 ceil(log₂(2k)), N≥10B+100 one has

    (2B−1)(N−2B−23) > 2h(N+2)+2.

Indeed h≤42+9·bitlength(m+k+2)≤B/2, and N−2B−23≥4N/5. This pays the full missing interval even allowing the two extra updates. Consequently the recompiled table solves F when that long and meets Q(N−h) on all positive name-one words of length N in range. This defeats the demonstrated timing obstruction by advancing the physical frontier, without changing the computed answer or verdict. It makes no assertion about untested full-SAT failures.

Compare [PI-126](../../proofs/path111.md), [E119](../E/cycle119.md) and [A110](../A/cycle110.md). Long monotone sweeps can continually introduce missing local scans. Reserving the marker creates a second, permanently known neighborhood only under the stated alphabet condition. This is not general linear speedup. Applying the [PI-132](../../proofs/original117.md) policy to this safe recompiler excludes sufficiently many such excursions on each surviving tagged success. PB yields existence, an FP selector yields generation, and verified selection gives the guarded version via the preceding trace check. Next remove the free-trit premise. No unrestricted PB ⇒ Many or independence claim follows.

**Control.** Run the Python 3 fence with assertions. It checks the counter fit and saving inequality only.

```python
checks=0
for i in range(24,4096):
    assert 4*((i-1).bit_length()+1)<=i
    checks+=1
for z in range(4,512):
    B=100*z.bit_length()
    h=24+9*(2*z-1).bit_length()
    N=10*B+100
    assert (2*B-1)*(N-2*B-23)>2*h*(N+2)+2
    checks+=1
print("D120",checks)
```

Expected D120 4580.
