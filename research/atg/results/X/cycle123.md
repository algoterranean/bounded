# X123 · Three ways to handle an advancing second tape

Cycle 123, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1, original inclusive square Q and arbitrary satisfying output. No separation hypothesis.

## X123a · Audit of PI-136, D122 and E122

I pass the three applications to [X121b](cycle121.md) under their respective hypotheses and chosen free rows. A lost success on any legal extension, an illegal certificate, uncharged dispatch time or insufficient saving on the claimed long name-one words would refute my review.

* [PI-136](../../proofs/packed122.md) has 4096 normal block values and 6144 flagged possibilities in the stated binary-away-from-zero special case. Their total fits ten trits. The blank normal block must receive the blank code. With the indicated residue, the physical coordinate determines the offset in the current ten-trit slot, so the zero flag is available in the cache. All recoded writes during a 2B chunk are in the common interior. On a right move the changed slots are from the initial cut up to the new coordinate exclusively. On a left move they run from just above the destination to just below the old cut. Only slots scanned on departure are used. A left arrival of the synchronized tape can process the incoming trit on the same lookup as the first exchange. Multiple emitted bits take one step each overlapping that transport. The per-step coding promise is essential. A syntactic reservation of a once-only marker must also check against later reentry to its initialization.
* [D122b](../D/cycle122.md) processes every non-origin trit at most once on the reverse pass. The input is frozen and the one changing work-one trit is part of the triple. Thus the newest trit acts first, after the fresh blank, with an absorbing result for an early exit. An origin stall with a changed trit requires the extra remembered symbol there. Repetition with that trit included precludes halting. The final physical work-one write can supersede the whole sequence because the head was stationary. [E122c](../E/cycle122.md)'s narrower return has no work-one changes. The computed state for processing the zero row can follow directly on the last advancing transition. The explicit map count, including the possible early exits, is polynomial only within the stipulated caps.
* In [E122b](../E/cycle122.md) a clipped work step can only increase actual displacement relative to the prescribed lower bound calculation. At a left input sentinel the current work lower bound is sound for the gap. At a certified release at zero all strictly positive slots are raw, and the pending arrival supplies the last missing value for the release action. The graph may overreject. The X121 application uses the separate synchronized variant.
* X121's return is constant-state and its origin is the only distinguished trit. Its advancing phase enters return after advancing past the last write. Choose idle synchronized visible actions on transfer and legal rejecting unused rows. On a name-one sweep the counter has filled all positive cells below the advancing frontier. In a complete exterior deposition the represented addresses are positive and strictly below that frontier. Hence the mixed blank and nonblank signature cannot appear. Phase i=2B already arrives at its starting position by completing a home ascent. Each i≥2B has the full descent and silent interior round trip. Subtracting ceil(5B/3) from 2B saves floor(B/3) even on PI-136's moving tape. D122 and E122 after folding save 2B−1. These gains cover the two-step delay at the stated thresholds. The named fragment does not cover all SAT inputs.

## X123b · A barrier to both fixed slot coding and polynomial explicit return tables

For sufficiently large unary s modify X121b with polynomially many states in s. Keep its unique error F of length 24·2^s on the positive name-one fragment, including the late sentinel and all on-time tagged extensions. On those long runs no fixed injective shortening of every aligned block on tape two of any width r≤floor(log₃ s) works, even allowing a special origin code. Moreover the reverse pass has at least 2^s different transformation effects on entry states, witnessed by actual successful inputs. Thus for k fixed neither PI-136's ten-trit code nor any fixed polynomial explicit closure cap of D122 or E122 suffices on these tables. This is a claim about those representations. It makes no general lower-bound assertion. A successful indicated code or fewer distinguishable reverse effects would be a counterexample.

**Full blocks.** Keep the synchronized padded counter and input sweep of X121b. Work two still moves right at every advancing step. Starting at a positive address, for each r from one through floor(log₃ s), pad to the next multiple of r and deposit all 3^r words of length r, consecutively and without gaps, on the advancing tape. This finite schedule uses O(s log(s+2)) states before taking the product with the other control. It finishes long before the designated F reaches the sentinel. Each sufficiently long successful tagged extension realizes every normal r-block in that same run. No r−1 trits encode all 3^r possibilities. This applies to a common code independent of block index as used in PI-136. A position-dependent encoding of this known prefix could avoid the obstruction.

**Return.** Write a zero separator following that schedule. Subsequently write one for an input one and blank otherwise. Use X121's recognition of the variable-two positive unit after a positive name-one prefix, triggering only after the separator. Keep the number of prior complete clauses modulo s as j. On the step recognizing the last bit of this unit, still write the current bit and advance. Freeze both other heads. In the reverse scan, count left moves from the fresh blank. Retain the bit at offset 39+24j, then continue left silently. At the separator emit that bit if allowed by the retained name-one mask and otherwise emit an allowed value. Emit one and accept on the next step. Terminate also on an unexpectedly early separator, using a default allowed bit. These are polynomially many states. All control products, marked destinations and unused legal rows have polynomial construction and width in s. No delay is added on the name-one tests.

**Actual effects.** Take C tautologies on name one where C is arbitrarily large. Let their last s orientations be independent, indexed backward starting at zero. A positive sign has third token bit zero and a negative sign has third token bit one. Follow by the unit on variable two and enough tautologies to give total length at least 2m where m=24C+18. The return takes at most the advancing time plus two, fitting Q(2m) as in X121. Both first bits are valid. The closing bit at m has offset one from the fresh blank. The previous phase at p=m−1 used the normal extra pair since neither p nor p−1 can equal 24·2^s. In reverse order after the closing bit we see positions p,p−1,p,p−1,p−2,…,1. Thus the monotone outward occurrence of position t has offset m+3−t. The sign bit of clause j from the end is at t=24C−24j−18, giving precisely 39+24j. Choose C large enough that all of this lies beyond the separator.

The return state after consuming the fresh blank may be any of s countdown choices by varying C modulo s. Its visible scans at entry are fixed on these examples, with tape one at a new blank and input on the closing bit. Every combination of the s signs is possible for every choice. The map induced by the written segment from the separator through the latest write, in reverse traversal, therefore records all s bits on those entry states. Each segment gives its answers independently of the earlier writes. The segments alone require 2^s distinct maps in the unrestricted composition closure. Even if zero is treated as a special termination case, the post-separator segment still distinguishes them by their different stored bits on reaching zero. The earlier ternary prefix also violates E122c's syntax.

Every pre-sentinel history on the fragment still allows a sufficiently long extension through this return. A120b loses the all-blank flag and the retained tail before reaching the separator for large C. Then the zero and nonzero scans yield different visible actions. The same propagation as X121 excludes erasure, so E119/A120 still incur all those unknown scans. One may exploit the predictable schedule or store only one selected bit while advancing. This barrier does not apply to such alternatives. A next test is a representation using the actual joint distribution of attainable entry states and written data subject to the timing budget. No PB ⇒ Many or independence conclusion follows.

**Reproduction.** Python 3. This verifies offset arithmetic and distinguishable maps on the final recorded segment. Earlier tautologies and full machine construction are omitted.

```python
from itertools import product
tests=0
for s in range(1,9):
    effects=set()
    for bits in product((0,1),repeat=s):
        def clause(v):
            return "00001"+str(v)+"10010101"+str(1-v)+"100101001"
        raw="".join(clause(v) for v in reversed(bits))+"000010100100101001"
        assert len(raw)==24*s+18
        history=raw[:-1]+raw[-3:-1]+raw[-1]
        rev="0"+history[::-1]
        found=tuple(int(rev[39+24*j]) for j in range(s))
        assert found==bits
        effects.add(found)
        tests+=1
    assert len(effects)==2**s
print("X123",tests)
```

Expected X123 510. No priority claim.
