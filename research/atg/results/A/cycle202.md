# A202 · Repair the net work change or hide a clipped move

A for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), original [v1](../Z/cycle32.md), inclusive Q and any satisfying assignment. External results. Compare [A198](cycle198.md), [PI-164](../../proofs/rewind201.md), [PI-125](../../proofs/unit110.md) and the parent repository's adaptive replay note. No general replay of an old external transcript or speedup is assumed.

## A202a · Independent audit of PI-164

Independently verified mathematical result. I pass the proof, including its first-scan guard and short patch. Any overrun, incompatible irrevocable output or failure of the external short patch would refute this audit.

* The first crossing of the earliest marker identifies a prefix read completely before any tail bit. The actual physical walk through this point is literal e. The static suffix test and history are accumulated before the wall action. A listed terminal match ending on arrival after exactly W actions is tested **before** disabling the service. The work depth lower bounds are sound under monotone clipping. Enumerating depths 0 through W on each tape covers every W-step displacement since a larger depth cannot clip during that many actions. The inverse rows restore the last overwritten trit first even if many consecutive writes occupy the same stalled cell.
* On any actual passing positive, an emitted prefix p up to arrival at the physical wall agrees with **every** model of the original formula. A violation at position i gives the unit fixing i to that model's bit, or an opposite fresh unit at the first excess position, followed by k distinct tautological suffixes. Each positive extension has the same actions up to the offending bit or has already timed out. Thus all k are genuine errors. No claim about unseen right-wall actions is needed. A successful shorter run therefore prints p as well, including the d logged bits. It cannot accept successfully before the common cut, and its remaining length includes those d bits. Suppression even on halt is safe. If the old wall itself is pending after its deadline, any shorter success beginning at the cut already contradicts that lateness under the W bound.
* [D94a](../D/cycle94.md) tests compatibility on **the patched short inputs only**, at |F|+1. No service is attempted there. The same extension argument applies even when a halt is frozen or F is empty. In the outer simulation on a longer word, a simulated halt held by a matching trie prefix can be released by n+2, well before Q. Otherwise the underlying machine continues with the same two work actions and logical input every row, including restoration rows. No loss on a final-update success occurs.

## A202b · The old displacement test can be replaced by a common edit at a later virtual state

Conditional theorem. Keep PI-164's horizon, shortening, marker and history gates. For each covered entry it suffices that **either** PI-164's rewind works **or** the following finite calculation succeeds. A single table may dispatch differently on different observed records. It sees no list-membership flag.

Let t≤W be the true number of rows since the cut, and d the number of emissions there. For each feasible pair of initial work depths from PI-164, reconstruct the initial trits of every actually visited site by its first scan, including the pending final scan. Use the supplied marker and all actually observed prefix cells as known input in their correct relative coordinates, and S′ plus the virtual wall as known on the right. Simulate off-line r≤W replacement rows from the same cut state. An unknown first read or earlier halt fails this choice, allowing the end of the simulation to be just before a halt row. The modified computation may use trits of known sites and all its own writes. Require the following for all feasible pairs.

1. At the endpoint the replacement is live in one common state at a common virtual input position. Its r rows have a common emission count d′≤d. For simplicity choose the same r for all pairs.
2. For each tape independently express the displacement from the actual endpoint to the virtual endpoint and the finite map of trit changes from the actual final tape to the virtual one in coordinates relative to the actual endpoint. Both the displacement and the map must be identical across all pairs. Include **only** positions whose trits differ. All other trits, including unknown ones, already agree.

The representative depth W preserves all relative computations, including endpoint comparisons. There are ≤(W+1)² pairs per fixed lower-bound record. All prefix reads in the additional calculation have known values either from the matched marker or from that record. Compile the common edits in polynomial time from these records. A wrong endpoint or extra time on a refusal would refute this test.

At the real wall, visit the two extreme edit offsets on each tape, including zero and the final target among the extremes. Write each specified change once and finish at the prescribed target. Move along the interval, visiting the smaller endpoint then the larger and returning to the target. The span is ≤2W since both runs stay within W of the common starting site. Even 6W moves plus a final stationary write suffice. No movement crosses the hidden origin for any feasible pair. Hold the faster tape with identical rewrites. Simultaneously return the input to the required physical representative, at most 2W moves. Use the first suffix cell as in PI-164 for any virtual suffix position. Keep the exact marker offset inside the marker and reset the detector to idle strictly left of its beginning. Every later approach then crosses the full marker. Start the common live state, suppressing exactly d−d′ further emissions. PI-164's guard proves these agree with the already emitted prefix. No comparison of whole outputs is required.

The physical time through acceptance is bounded by Q(n−3)+t−r+6W+1≤Q(n) at PI-164's cutoff. This includes loading the first edit at the pending wall and the last possible accepting emission. Every refused test still takes e's row immediately. Pay the fixed product of tries, short offsets and edit chains, with all 36 rows, exact widths, both shifted halts and marker. All state bounds precede the single choice of b. When r=0 and the edit is unique this is a direct restoration. More generally arbitrary earlier ambiguous clips are immaterial if the two motion/write histories coalesce by the chosen endpoints.

**Equal-length extension.** Allow |S′|=|S|, keeping the same freshness and semantic obligations. Suppose r≥t and the virtual endpoint is at its right wall with no edits and zero head offsets. Use the physical positions of S for the corresponding positions of S′ with the new symbols read from control. Maintain the explicit marker and suffix offsets until leaving the marker leftward, using the same detector for reentry. At admission take the virtual wall row **on the pending physical wall action**. With no transfer charge the time is at most Q(n)+t−r≤Q(n), even with suppressed emissions. More generally any explicitly costed common transfer taking at most r−t rows suffices. An earlier transfer without evidence of the unread remainder would need a separate guard.

## A202c · Counterexample to reconstructing a cut from the wall alone

For every q-state passive deterministic observation of the original native scan stream, there exist two equal-length positive words for one fixed e with identical observer state at the cut and wall, identical terminal history and identical final work tapes and positions. Their first work heads at the cut differ. Thus even arbitrary probes on the final work tapes cannot always reconstruct the initial work positions without revisiting distinguishing input or having preserved additional information. This claim concerns literal work simulation and passive control. It excludes neither accounting with the entire input length in unary nor charging a fresh read of the different header.

Write U for the positive unit on name one. Take A=(1,−1), B=(1,1,−1), M=(−1,1), all tautologies. Use

    U^a A U^b B U^c M S,        S=U M,     S′=M U.

Scan from left to right in a fixed finite parser. Move the first work head right once on the closing bit of each U before A, keep it still until B, then move left once on the closing bit of each U up to M. All writes leave both tapes blank. At the first post-M bit make one more left move, then keep both heads still. Accept with bit 1 at the wall on S′, rejecting there on S. Complete all 36 rows with the usual widths, marker and shifted halts, rejecting malformed branches. Each replacement accepts by n+2 and solves the unmodified formula too. M itself is the first raw occurrence of that marker in the prefix. The lengths can exceed any fixed cutoff.

Let Q₀ bound the number of combined control states of e and the passive observer. On U blocks in the first phase the states enter a cycle of length p≤Q₀ after Q₀ blocks, since work scans are constant even at a clip. Choose a≥Q₀. After A the idle U blocks likewise have eventual period h≤Q₀. Set L=ph, b≥Q₀+L and c=a+L−1. Compare (a,b,c) with (a+L,b−L,c). At B the combined states agree, with the same prefix length. The last leftward blocks produce depths zero and one at M, and the additional clipped-or-moving left action after M gives depth zero on both. Thus the final records and work tapes coincide, even with any exact postcut trit probes. For W≥|S| and a>W, the saturated cut bound on each is zero and PI-164 cannot infer this first displacement from the scans. But A202b succeeds with r=t=|S|, no edits, d=d′=0. All possible depths yield identical work endpoints **between actual and virtual continuations for that depth**, even if depths differ among hypotheses. A decoder from the specified data that always gets both starting depths right would refute the obstruction.

These local examples do not promise that the list exhausts a PB horizon or that S′ is fresh for other lists. A202b removes the rewind and shortening requirements when a timely common edit exists. It leaves arbitrary divergent terminal histories and availability of a fresh alternative open. No independence or general PB ⇒ Many result follows.

**Control.** Python 3 checks clipping arithmetic and marker uniqueness, including boundaries. Expected A202 1024.

```python
def clause(*ls):
    return '000'+''.join(('010' if i>0 else '011')+'100'*abs(i)+'101' for i in ls)+'001'
U,A,B,M=clause(1),clause(1,-1),clause(1,1,-1),clause(-1,1)
P=U*10+A+U*20+B+U*30+M
assert P.index(M)==len(P)-len(M)
checks=0
for p in range(1,33):
    for h in range(1,33):
        a=80
        b=40+p*h
        c=a+p*h-1
        pair=[(a,b),(a+p*h,b-p*h)]
        assert len({(x+y,x%p,y%h) for x,y in pair})==1
        depths=[max(0,x-c) for x,y in pair]
        assert depths==[0,1]
        assert [max(0,x-1) for x in depths]==[0,0]
        checks+=1
print("A202",checks)
```
