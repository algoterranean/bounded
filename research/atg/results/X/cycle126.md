# X126 · Reconstruct the predecessor before reading its code

Cycle 126, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1, inclusive quadratic Q, any verifying answer. No hardness premise.

## X126a · Independent review of [PI-139](../../proofs/context126.md)

I pass the compiler including its [X124b](cycle124.md) application. A reverse transition requiring one scan too many, ambiguous boundary, lost emission or excessive recorded gain would invalidate the review.

**Certification.** The reverse-visible action on an exit includes the destination, input and work-one moves, final first-work write and emission. Continuing rows in return must be silent with frozen input and first-work position, with the current first trit included in the evolving triple as in [PI-137](../../proofs/maps123.md). The monitor need only overapproximate possible advancing paths. Even all constant-alphabet scan histories of length L from each finite control pair are polynomially many at fixed logarithmic multiplier. Include the current advancing write on a transition entering return. A duplicate effect under the same incoming vertex can use one code, but the same effect under two different incoming vertices is generally two keys. The source o is not an end vertex and its code length is never needed.

**Decoding invariant.** Number complete blocks 1,…,H with ending vertices v₁,…,v_H. Write d_i for the chosen length at v_i. With H≥1 complete blocks and r<L partial symbols, the physical free position is

    d₁+…+d_{H−1} + min(r,d_H).

The newest block in control knows v_{H−1} (or o) and its own effect. A continuing blank plus r literal updates pays for the entire min(r,d_H)+1 leftward displacement to the rightmost symbol of the penultimate code when it exists. No earlier code is required if any of these steps exits. While consuming effect i>1, a continuing block of L real updates pays d_{i−1} to read the predecessor right to left. Its decoder is selected by v_{i−1} and recovers v_{i−2} and the required effect. No marker denoting length is needed. Arrival at the physical left wall clips the departure from the leftmost code's first trit, but o is then known and discards that displacement. The retained origin handles true logical writes and stalls separately. With H=0 use only the fresh blank, the partial symbols and the origin. At a known absorbing effect a single update performs the visible exit even if its logical first step already exits.

**Timing and scope.** A full successor with a predecessor contributes exactly the predecessor code width to the scheduled p, and that width is positive. Thus the gain 2B−max(1,p) covers all the claimed full-block contributions. In the exceptional p=0 case none were counted. At a shortcut the upcoming advancing observations use blank tape-two scans, irrespective of the locations of physical code trits. Ordered writes execute concurrently with the synchronized endpoint bookkeeping. All needed finite buffers have O(B+L) trits or bits besides polynomially many control choices. With a checked monitor and phase conditions, the finite histories, encoded stack comparison and charged boundary updates are length inductions on polynomial arrays as in [PI-89](../../proofs/induction65.md). This audit is on paper.

For X124b, the saturated counter of the constructed schedule must enforce blanks on **every** continuing write past T. This includes the trigger and can be enforced on the default rows. Blocks 1 to J occupy addresses 1 through JL inclusive, covering the marker even if T is a multiple of L. Arbitrary effects there fit d=L because there is only one predecessor per numbered vertex. At * the only word is blank, and J and * provide the two possible predecessors. The end of the first such blank block has already deposited the last numbered code. Including the origin this costs 1+(J+1)L writes. Thereafter every L consecutive advancing writes include exactly one deposit. The synchronously swept padded counter, independent of tape two, has already filled every address represented on an exterior ascent. No mixed signature disables it. Discarding one shortcut per early write is conservative. For k polynomial in s the remaining count on N=24·2^s is N−poly(s) or larger for large s. Each saves at least 2B−ceil(2B/8), which pays the claimed 2h(N+2)+2 in aggregate because h≤B/32. The exceptional F is therefore repaired without losing productive extensions. This application depends on the enforced tail condition. The high transformation counts of X124b do not contradict it.

## X126b · An ambiguity without the predecessor

Consider the proposed weakening that stores just the effect per ending vertex, omits the predecessor even at a merge, and reuses the same one-trit code for every singleton effect dictionary. A boundary may still know the immediate predecessor of the latest complete block in control. This data alone does not suffice. The following pair of valid computations has identical reduced records but different required answers.

For any large positive integer t take t tautologies on name one, then one unit of either sign on name one, then a final tautology. These two raw words of length n=24t+39 differ only at the sign bit p=24t+6. They force opposite answers. Starting at position zero, run an advancing chain on tape two and synchronized input and work one. Keep work one blank. Write blanks except at tape-two position p, where the write is one on the positive input and blank on the negative. Upon writing index a=24t+24, move all three heads right as usual and enter a common return state without the sign. In return walk left 19 moves on tape two alone from a+1 to p. On the next update emit one if the scanned trit is one and zero otherwise, and accept. Both runs cost a+21<Q(n). This uses O(t) live states, all 36 rows and O(t log(t+2)) marked bits. Shorter inputs can halt rejecting on the right sentinel before entering return, with synchronized unused defaults. Ordinary construction costs polynomial time in t.

Use L=8. After the origin all advancing blocks through 3t are blank. Give these successive distinct vertices. The next block ends at v₊ or v₋ according to the sign, so each ending vertex has a singleton effect. These effects differ since an entry countdown can read the distinguished trit. The next blank block merges the two into vertex u. A last blank block enters vertex v from u. At return no partial trit remains and both retained latest effects are identical, with the same immediate predecessor u. Under the weakening every deposited code is identical in the two runs. Visible heads and scans agree and the earlier input prefix retained by [PI-135](../../proofs/marker121.md) does not reach p for sufficiently large t at fixed k and multiplier. The origin and held data also agree. The frozen-input decoder cannot determine which dictionary to consult for the block of p. Under PI-139 the code at u distinguishes its two keys even though the blank effects agree. That single trit suffices.

This refutes the reduced-record rule only. Distinguishing the two codes by assigning different trits in singleton dictionaries or carrying an additional sign flag in control could also solve the example. A counterexample to the ambiguity would require different reduced records or a common satisfying answer. A next test is whether the choice of singleton codes can absorb predecessor distinctions with a bounded lookahead on return and no late exit. Neither PB ⇒ Many nor independence follows.

**Reproduction.** Python 3. Check the pair construction and reverse cursor arithmetic with varying widths. The test omits transition synthesis and monitor closure. No priority claim.

```python
from itertools import product
count=0
for h in range(2,8):
    for ds in product(range(1,5), repeat=h):
        for r in range(4):
            x=sum(ds[:-1])+min(r,ds[-1])
            x-=min(r,ds[-1])+1
            for i in range(h-2,-1,-1):
                assert x==sum(ds[:i+1])-1
                x=max(0,x-ds[i])
            assert x==0
            count+=1
def clause(signs):
    return "000"+"".join("01"+v+"100101" for v in signs)+"001"
for t in range(1,128):
    pair=[clause("01")*t+clause(s)+clause("01") for s in "01"]
    diff=[i for i,(u,v) in enumerate(zip(*pair),1) if u!=v]
    a=24*t+24
    assert diff==[a+1-19] and a%8==0
    assert a+21<(len(pair[0])+2)**2
print("X126",count,127)
```

Expected X126 87360 127.
