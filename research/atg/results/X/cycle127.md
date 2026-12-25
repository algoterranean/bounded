# X127 · Local formula counts, moving errors and exact block rewrites

Cycle 127, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Native marked v1 on all positive challenges, inclusive Q, any verifying answer. No separation assumption. The two extensions below are proposed proofs for independent review.

## X127a · Audit of [PI-140](../../proofs/grammar127.md)

I pass the stated theorem. A missing word on a promised successful trace, a wrongly excluded legal factor or a failed positive transfer would refute the audit.

* The six-token grammar in [checks.py](../../baseline/Track_A/checks.py) implies the displayed count. Just prohibiting consecutive signs would be insufficient. In that relaxation even the four nonsign tokens have raw rate 4^(1/3)>1.5. The interval visited in l rows is contiguous and has at most l sites, including endpoints scanned repeatedly. Given its initial values, sentinel labels, offset and live state, the advancing machine is deterministic with blank second scans. The final movement can leave the interval without consulting another site. No history of prior turns or choices is needed. A terminal halt that writes junk can be executed directly, dropping unused tape effects.
* The [PI-135](../../proofs/marker121.md) signatures observe unchanged lower positions throughout a passage. Every digit-blank-digit violation in a disjoint triple requires a distinct exception, so the exterior signatures used for the advancing gain are excluded. For [PI-136](../../proofs/packed122.md) the common cache interior covers even an entire new partial block. The encoded shift during 2B advances is positive and at most ceil(2Bd/L), so the exact gain is at least floor(B/50). Origin, first pending arrival, simultaneous endpoint write and final output require no additional step.
* In [PI-132](../../proofs/original117.md), a miss of the compiler implies an original miss on every positive, since the promises cover all original successes. This suffices also when the short repair conflict gives many compiler misses. For tagged successes the required gain is precisely Q(n+h)−Q(n), inclusive of equality. No lower bound on greedy visits follows from grammar.
* In [X124b](cycle124.md) the padded first-work digit sweep leaves a binary prefix with a blank frontier, and the reverse query can preserve every second trit. Choose those preserving rows, including the unused final writes. Thus a=0 works throughout the intended runs. The missed N=24·2^s test itself also has this geometry through its two extra updates. At k polynomial in s, at least N−2B disjoint advancing excursions exist. For B≥1000 bitlength(m+k+2) and sufficiently large s their total gain covers 2h(N+2)+2 (indeed h≤9 bitlength(m+k+2)+33 and N/B tends to infinity). This argument uses no cutoff at address T. The result is compatible with exhaustive short probes because it chooses L much larger than their reachable full-width region. Arbitrary irrelevant rewrites on a monotone reverse sweep can be dropped on departure from positive addresses, keeping real clipping writes at the origin, or handled by X127c below.

## X127b · Two simultaneous positive error fractions

Keep PI-140, replacing both constant error budgets as follows. During advance, every positive-index interval of length at most L on work one is within floor(L/100) changes of a binary prefix followed by blanks. Different intervals and times may use different witnesses. On the second tape permit floor(L/100) changed sites per aligned L-block at any time after switching relative to that block at the switch. Both fractions hold simultaneously without loss of the claimed gain. The promises may be restricted to successful traces. An excessive code count or a marker collision under the new local promises would falsify this strengthening.

In token order 000 through 101 the three-successor-step counts are (7,3,5,5,8,7), obtained by cubing the allowed adjacency matrix and summing rows. Hence the raw factor rate is at most 8^(1/9)=2^(1/3), with a constant for offsets and truncation. A ternary Hamming ball of the given radius has volume at most

    V = 200^(L/100) (1+2/200)^L

by weighting each error by 1/200 before summing over all distances. Both enlarged lists still fit since

    2 · 2^(1/3) · (200^(1/100) · 1.01)^2 < 3^0.99.

The strict gap absorbs q and all polynomial factors in L by increasing the constant in L. The advance enumeration inflates the starting local work-one list, and the later tape-two test inflates the resulting dictionary. Choose W starting with floor(L/3) disjoint digit-blank-digit triples to exclude exterior matches by the promise on this single interval. All further arguments are PI-140's. The estimate does not make unrestricted ternary first-work data cheap.

## X127c · Return writes with small reachable dictionaries

Use [A124a](../A/cycle124.md)'s return rule (stationary visible heads on continuing rows), with arbitrary emissions, edits, turns, and a final phase ignoring work two. Use X127b's advancing premise only. Begin with the dictionary of possible advance words **before** adding later changes. Enlarge it by the following finite graph, preserving the two block sorts.

* From a word and an arbitrary offset, return state, visible input scan and first-work trit, follow the exact local block experiment through its first departure. Take the resulting old word as successor only for a continuing departure. A halt, final transition or loop requires no successor. At the origin clip left moves. Internal repetition on the state, work-one trit, offset and entire mutable word is decisive since the input scan cannot change. This costs at most 3qL·3^L rows per experiment.
* Add all such one-visit images from the initial dictionary to accommodate the first, possibly interior entry. From then on take only endpoint entry experiments. Close under all such images if the dictionary still fits d trits. The closure and capacity test are polynomial because even the unrestricted universe consists of 2·3^L words with flags. On test failure the compiler may simply copy the original. Alternatively stop expansion after any fixed h additional generations and require membership of every actual departed word on the successful traces in question. This bounded list always fits by the same strict rate gap, since the additional factor is at most (1+12qL)^(h+1) and C can depend on h. In particular it suffices that each block undergo at most h subsequent visits changing its word at departure. Visits leaving the word unchanged are unlimited.

During return keep the current full raw word and offset in control. Its code in the cache may be stale. Simulate **one logical update per native update**, changing the raw word without testing membership until a continuing departure. On that very update commit its exact new code to the cache and load the exact next raw word from the neighboring code, both strictly inside the common cache interior. The one-step cut exchange is remote. A staying head, clipped move, interior turn or emission takes one step. The terminal or final transition needs no new code. At the initial switch use the exact current partial block with blank suffix, including a fresh blank block at alignment. Thus only the membership at departures matters. If a lookup fails reject. Enumerating the extra raw trits in control and every marked row is polynomial. The PI-140 gain on advancing trips is preserved.

This exploits reachability of **words**, distinct from A124's congruence on all words. For instance a literal read-only return has trivial closure even with arbitrary revisits and a state family distinguishing all words. More generally a sweep can complement every nonmarker trit and reverse on a fixed marker trit, retaining markers. Take direction as a state bit, toggle blank with one on each nonmarker, and let zero reverse the direction and move one step in the new direction. A finite control counter can stop after a prescribed number of marker hits. Every ordinary endpoint experiment that leaves the block has either toggled only its entering edge, made an even retracing with no net change, or traversed the whole block toggling every nonmarker. Indeed two interior reflections trap it between two markers. A first reflection at the entering edge can instead send it inward. At origin a clipped left step cannot escape to the right without first encountering a marker there, which then reverses on that very first encounter. Hence the same classification covers continuing exits. For each seed after the initial interior experiment, all later images differ by combinations of the two edge toggles and the full nonmarker toggle, at most eight words. Repeated full passes can change every cell of ordinary marker-free blocks, well beyond a Hamming ball. One may add disjoint read-only probe states without enlarging closure.

An omitted continuing image or nonconstant physical crossing overhead would falsify this assertion. Unrestricted programs can have large reachable dictionaries. Neither unrestricted PB ⇒ Many nor a nonproof is established. No novelty claim.

**Finite controls.** Python 3 checks the rate and the sweep classification through width six. It does not verify the marked compiler.

```python
from itertools import product
arcs=((1,2,3),(0,),(4,),(4,),(4,5),(1,2,3))
v=[1]*6
for _ in range(3):
    v=[sum(v[j] for j in row) for row in arcs]
assert v==[7,3,5,5,8,7]
assert 2**400*200**6*101**600 < 3**297*100**600
cnt=0
for n in range(1,7):
    for w in product(range(3),repeat=n):
        for o,i,d in product((0,1),(0,n-1),(-1,1)):
            a=list(w)
            seen=set()
            while (tuple(a),i,d) not in seen:
                seen.add((tuple(a),i,d))
                if a[i]==0:
                    d=-d
                else:
                    a[i]=3-a[i]
                i+=d
                if o: i=max(i,0)
                if not 0<=i<n:
                    diff={j for j in range(n) if a[j]!=w[j]}
                    assert diff in (set(),{0},{n-1},{j for j in range(n) if w[j]})
                    break
            cnt+=1
print("X127",cnt)
```

Expected X127 8736.
