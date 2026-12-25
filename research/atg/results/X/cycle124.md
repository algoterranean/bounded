# X124 · Audit and limits of short effect codes

Cycle 124, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Original full marked v1, inclusive Q, all satisfying assignments. No separation premise.

## X124a · Review of [PI-137](../../proofs/maps123.md)

I pass PI-137, including its application to [X123b](cycle123.md). A delayed short exit, an extra code digit, incorrect origin movement or nonpolynomial table would refute the review.

* For H≥1 complete blocks and r<L partial symbols, the free position is (H−1)d+min(r,d). The newest complete block and partial are available in control. When H≥2 the previous full code ends at (H−1)d−1. Reading the fresh blank and r partial symbols takes 1+r updates, sufficient to reach that end. In case of an early exit discard this walk immediately, performing all visible actions on the actual exit step. If H≤1 there is no positioning requirement.
* If a full block exits, the absorbing action includes the final write to the stationary visible work cell. The early exit may take one update regardless of the first exit's interior position. Otherwise d steps suffice for a complete older code while the simulated block consumed L continuing steps. The next physical position is the older code's predecessor, with clipping only at the first code. Its decoded first flag prevents a spurious additional read. The separately held true origin handles repeated clipped writes and scans. A pending left arrival of work one after the phase change uses its new physical symbol to update the cache before evaluating the blank row.
* Within a shortcut the 2B consecutive advancing transitions encounter at most floor(2B/L)+2 logical blocks. Only d writes per block can be scheduled, with the first complete block requiring none for its own predecessor. If none occur the positive duration is still covered by the stated bound. All incoming second-tape observations are predetermined blanks. The physical trits to be deposited and their order can therefore be tabulated. With L logarithmic in the declared data and B as in PI-135, this enumeration, map lookup, width calculation and guards fit polynomial time.
* X123b's zero is an immediate visible exit, even with a live countdown. The 8-trit classification has at most 256 words with no zero plus 255 possible trailing words following the rightmost zero. The count includes the empty trailing word. Thus a first flag with these effects fits seven trits. The closure of the full monoid need not be enumerated. The binary padded counter and synchronized visits are those in X121b, so each phase after 2B supplies the required excursion. At the stated scale h≤B/32 and N−2B≥4N/5 when N≥10B+100. The savings (N−2B)(floor(B/4)−14) exceed 2h(N+2)+2. These writes include every member of the exhaustive prefix.

The finite-identity argument also passes at fixed identity width l. Its required multiple may grow exponentially with l. No polynomial construction for a growing l is asserted.
## X124b · Short blocks with all ternary return effects

For all sufficiently large integers s there is a valid native table of marked length polynomial in s retaining [X121b](cycle121.md)'s exact timing and single miss on the positive name-one fragment. Write w=floor(log₃ s). At every fixed width 1≤r≤w there is one aligned non-origin block of tape two realizing all 3^r words with **pairwise different reverse effects**, even on reachable entry states of actual successful computations. This excludes lossless recoding of an isolated such block of effects into r−1 trits independently of the rest of the history. The return also has at least 2^s different effects on genuine written prefixes. A successful shorter context-free code, unrealizable testing state or late verifying output within the stated tests would refute this claim.

**Advancing phase.** Keep X121b's input, tape-one sweeps, parser, output on name-one words and debt rule. In particular the designated exceptional word is 2^s identical tautologies on variable one with raw length N=24·2^s. Tape two advances from blank to blank on every nonterminal step in this phase. Index its writes from zero. Put H=24(4w+s) and T=(H+3)². Use the following data on tests beginning with 4w+s tautologies of length 24 on variable one. Each clause has either orientation of the two opposite signs, giving one freely chosen bit at its sixth raw position.

* Store the first 4w bits of this kind in control. Interpret their binary value, reduced modulo 3^(2w), as 2w ternary digits. Each digit word is possible since 2^(4w)≥3^(2w). Write these digits in order at addresses T−2w through T−1.
* Store the remaining s orientation bits on tape two by writing one or blank at their first data phases. For position i≤H the address is (i+1)²−1 because the frontier is reached then and H<N. This lies below T−2w. Earlier bits used for the 2w digits need not be written on tape.
* At T write the marker one. At every other unspecified address, including after T, write blank. Counters saturate after T. Use fixed default data off the specified prefix format. All address and orientation operations fit polynomial control, since each reported number is polynomial in s, including 2^(4w).

All actions are lookups on the same advancing update. The ordinary mask parser keeps working on every positive name-one word. Every sufficiently long name-one success retains the exact Q timing, even with the new tape data.

**Query after writing.** Append arbitrarily many tautologies after the data prefix and let C be the total preceding clause count. After the marker has been written allow X121's variable-two unit trigger. On recognition at its closing bit, still write blank and advance once. Use C modulo 3T to select any pair (j,a) of address 0≤j<T and trit a. All pairs are realizable with arbitrarily large C independently of the data. Freeze input and tape one on entry, with the closing bit under the input head and a fresh blank on tape one. Walk left on tape two through all blanks until the first one. This is precisely the marker at T. Continue left using a countdown to j. Emit the Boolean answer to the test of equality with a if allowed by the earlier SAT mask, otherwise emit an allowed bit. Emit one and accept on the following step. The reverse state includes the countdown and test trit but no stored duplicate of the earlier data. The marker-dependent state change still prevents A120b erasure after losing the summary on an arbitrarily long return.

With all earlier clauses tautologies, either response verifies. Place more tautologies after the trigger to reach length at least 2m for m=24C+18. The whole accepting run costs at most 2Q(m)+2≤Q(2m) by the original advancing count and the reverse distance. All test states therefore come from on-time native runs. The construction is uniform in unary s with polynomially many states, including products of the counters and stored orientation data. Fill all 36 scan rows and both halt destinations at the full width. There is no input-specific advice.

**Separation.** For each r≤w the 2w consecutive digit positions contain an aligned whole r-block. Fix one such block. All words appear there while keeping the outside data fixed. Two words differing at j are separated by the same query j with the first word's trit as comparison value. On entry into this block the visible scans and countdown state for this query agree, with both bits allowed. Exiting actions differ. Thus all 3^r effects must be distinguished even if the isolated code is specific to this address. The same query argument on the s separated earlier writes gives 2^s different full prefix effects.

**Syntactic obstruction at all tested widths.** In fact τ_r=3^r for 1≤r≤T on the full family of reverse triples. In the countdown phase any designated offset up to T−1 from the right end can be queried against any trit, regardless of marker symbols. An arbitrary word pair is therefore separated at a differing position. For k fixed or polynomial in s every permitted L bounded by a fixed multiple of bitlength(m+k+2) eventually lies below T. Thus PI-137's stated test fails even when L is chosen after seeing the table. The claim about all possible words and common reachable contexts applies only through w. At larger widths the obstruction here concerns the syntactic test.

**Limit.** The short full-entropy region is localized. An implementation can cache those 2w trits in polynomial control. It may use address-specific slots for the larger region and a much shorter representation of the blank tail. Even a raw representation through T followed by a reserved marker protocol could avoid the stated uniform isolated-block test. This does not lower-bound such alternatives, arbitrary recoding, choice of a different satisfying output or restricted reachability analysis. The next test is a safe transition from dense uncompressed prefixes to sparse or repetitive continuations, charging the transition before any early reverse exit. PB ⇒ Many and independence stay open.

**Reproduction.** Python 3. The checks cover reverse-code alignment, offset queries on all small words and digit-address bounds. They do not synthesize a native transition table.

```python
from itertools import product
paths=0
for L in range(2,17):
    for d in range(1,L):
        for h in range(2,7):
            for r in range(L):
                pos=(h-1)*d+min(r,d)
                for t in range(1+r):
                    if t<=min(r,d):
                        pos-=1
                for j in range(h-1,0,-1):
                    assert pos==j*d-1
                    pos=max(0,pos-d)
                assert pos==0
                paths+=1
effects=0
for r in range(1,8):
    seen=set()
    for word in product(range(3),repeat=r):
        seen.add(tuple(int(v==a) for v in reversed(word) for a in range(3)))
    assert len(seen)==3**r
    effects+=len(seen)
for s in range(3,10000):
    w=0
    while 3**(w+1)<=s: w+=1
    H=24*(4*w+s)
    T=(H+3)**2
    assert T-2*w>(H+1)**2-1
    for r in range(1,w+1):
        start=T-2*w
        aligned=start+((1-start)%r)
        assert aligned+r<=T
print("X124",paths,effects)
```

Expected X124 6800 3279. No novelty claim.
