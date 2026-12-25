# A51 · Adjacent intervals with frequent names

A, Cycle 51. Independent review of [E51](../E/cycle51.md) and [X48c](../X/cycle48.md). A51b proposed for E and PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../../Geometry_and_Independence.tex), [PI-59–61](../../proofs/native48.md). Keep native two-tape tables, inclusive (r+2)² deadline and every exact-length satisfying answer. No complexity hypothesis.

## A51a · E51b passes

For every fixed rational ε>0 and 0<δ<1, take the cofinal interval assertion of E51b and its stated occurrence-restricted predicate. Its negation asserts eventual failure of every eligible table on at least one raw word in the interval. I checked both the antecedent editing result and the assembly.

* The second restriction in X48c returns discarded stars to the specific original assignment. For a fixed resulting depth-t tree and fixed original, any path with k new free tests is determined through test k by its k levels and k answers. At other levels follow the original value. Require distinct queried positions. A union gives at most (2tq)^k. With E51's k>6/a the failure after union over O(L) output and normalized query bits tends to zero. Every designated thinned pool has expected size Ω(L^(3a/2)). For the at most k free tests on each path a distinguishing pair of paths can be realized with ≤2k+1 changes from the original by retaining just coordinates tested on either. Thus the constant-radius probes detect all relevant coordinates. At most O(2^k L) are marked. Independent trial amplification is applied to a fixed tuple after the simultaneous first restriction and before union over frozen tuples and targets. This avoids simultaneous success of just one second restriction.
* Fixed original banks with logical edit counts O(M) at any lower size M give exp(O(M log M)) versions, including all physical replicas of any given bit. Given a version and an M-bit key, the slot and visited prefixes are deterministic. No raw history is counted in this estimate. I checked details that could violate the separation. Preprocessing registers overwritten on entering the cursor routine have residual suffixes from the raw computation. The external simulator can keep these suffixes from that computation separately. The return labels, segment offsets and updated q fields are fixed by global layout. The emitted answer length uses the actual word and visited backup only. Equal keys need identical witness conditions, not identical static rows or raw preprocessing trajectories. Membership in the selected module and the duty to provide a successful trace are distinct guards. A raw call directed to another module is defaulted on this interface. All required fields are therefore obtainable with the claimed shallow maps.
* At adjacent horizons the exponent for a live slot in units of N is (1+β+3a)/2<1. Even the O(L²) tape trips fit r² since 2β>1. The global dispatcher uses logarithmic digits with fixed sweeps and visits no larger module on a smaller raw input. In the case δ=β^b include r=ceil(n^δ) in the last module, where rounding only changes the floor by a bounded factor. Across designations Kβ^b>1 is sufficient. To keep the growing threshold even on syntactically broken inputs use [X49b](../X/cycle49.md) on guarded fields with explicit defaults. Opposite polarity uses the endpoint in [E49b](../E/cycle49.md), where every variable occurs at most twice.

## A51b · Arbitrary repetitions, and exceptions to the distinct-clause bound

Let D(r)=max(2,floor(h/l)) as in X49b, with h=binaryLength(r+2), l=binaryLength(h+2). Change the v1 verifier to require

> At most D(r) distinct names occur in more than D(r) different clause positions.

Count a name just once per clause, regardless of signs or repetitions. Equal clauses at different openings count separately. The exceptional names need not be specified or bounded in advance. Clause width is arbitrary. This syntax contains E51's growing-cap language and permits arbitrarily many occurrences of one name. It still excludes dense general incidence patterns.

For every rational ε>0, 0<δ<1 the E51b assertion with this predicate is independent over T₀ and V⁰. Thus cofinally often at admissible n one valid table of raw length ≤n^(3/4+ε) covers all raw words of lengths r from ceil(n^δ) through n in one model. Even syntactically ineligible words require a full rejecting trace. In the opposite model the negation holds, since the endpoint gadget of E49b has no exceptions. A proof of either polarity would falsify this claim.

**Pure syntax.** Count an opening if its clause contains the given name. Count a name by its numerical value, using the test on its set of openings. Both projections are bounded-number tests by the residue method in X49b, applied at most twice at thresholds ≤D(r)+1. Binary propagation, padding and rank checks below use the same convention. As in E51a we need the true universal implications of the tests in T₀. No totality of general counting is presumed in V⁰.

**Key at module horizon N.** Let M be the least power of two ≥√N. Reserve C=max_{r≤N} D(r)=O(log N/log log N). Call a name heavy if it exceeds the distinct-opening threshold. Preliminary rejection covers broken local syntax and empty clauses. Compute the sorted list H of heavy names ≤M and reject if its size exceeds D(r). Use no similar preliminary rejection on the larger names.

1. Store r and H. For each name i≤M outside H, store one record per clause containing i, with at most C slots. Retain the clause opening, i and two presence bits for the signs of i in the clause. For each name >M keep each literal at the first multiple of M in its stroke run, with its opening and one signed presence. This accounts for every large occurrence using ≤N/M records.
2. Attach to each such record the two signed presence bits per member of H for the same clause. Thus every clause containing a literal outside H has a complete description in its group of equal openings. For all remaining clauses keep a histogram of **presence**, one bit per padded 2C-bit mask. There are 4^C=N^o(1) such masks. Repetition of an identical all-H clause has no effect on the truth conditions or on the bound for names outside H.
3. The compressed predicate checks whether the number of large heavy names plus |H| exceeds D(r). For large names count distinct openings among their records, allowing repeated literals. These counts are obtained by testing each candidate opening once and then each possible large index once. For a small name its heavy status was already settled on the original word. A witness supplies consistent bits per nonempty record and one per member of H. For each occupied opening require either a true attached H literal or a true recorded literal at that opening. Test each present all-H mask on the assigned H bits. Every name is represented, including names occurring only in tautologies. The maximum is therefore exact, with zero for the empty conjunction. Assignment projection and zero-filled expansion are shallow. This proves both directions for every key arising from the scans.

**Native accounting.** A first pass measures r. The threshold can be computed by fixed register operations on O(log N) bits in polylog N time, with intermediate histories externally tabulated on r. For each i≤M make a full scan, latching whether i occurs in the current clause and incrementing a saturated counter once on its close. Append i to the H register strip only if the count exceeds D(r), with overflow latched and the sweep count fixed. H has O(C log N) bits. Each intermediate entry is the corresponding bounded-rank heavy small name among completed scans. For each small i and each ordinal ≤C, one further scan gathers both signs and the H mask at the qualifying close. A large anchor scan retains the selected signed name and accumulates the mask through the enclosing close. A separate scan per possible histogram mask detects a matching clause containing only H names. Blank H slots never match. Width and literal count never enter the control. Fixed polylogarithmic register sweeps suffice per token for comparisons, sign flags, address updates and capped counts. Visited ordinals, counted openings, partial ORs and the H strip have direct bounded tests on prefixes. The digit trips of [E49](../E/cycle49.md) provide shallow histories even within the register sweeps.

There are O(M C+N/M+4^C) scans, O(√N polylog N) states and key bits before the ROM, and O((r+1)√N polylog N) preprocessing time. Write the key sequentially on B. Reserve the first header cells. Use E51's ROM with L=Θ(√N polylog N) rounded to a power of two. The answer keeps one pair per occupied record or H entry with zero slots elsewhere, so E49's emission loop and time bounds apply unchanged. These polylogarithmic losses are absorbed by the two strict exponent margins of E51b. All masks refer to a bounded list carried by the key. No growing list of solver calls is used. The E51b sparse count and [PI-54](../../proofs/total44.md) replay apply on these keys.

**Next obstruction.** More than C exceptional small names would need a different encoding of all-exception clauses. The full presence histogram for t exceptional names has 4^t slots. At t growing faster than log N it no longer fits even a polynomial reserve. This only defeats the histogram scheme. The unrestricted native negative lower bound remains open.

**Reproduction.** From atg, run python3 -B verify.py --lean for inherited checks. The diagnostic below tests the signed-mask and opening rule with three names and a small fixed threshold, yielding 14112. No finite enumeration establishes the asymptotic statement.

```python
from itertools import product
lits=(-3,-2,-1,1,2,3)
clauses=[t for k in (1,2) for t in product(lits,repeat=k)]
count=0
for F in product(clauses,repeat=2):
    H={i for i in (1,2) if all(any(abs(v)==i for v in row) for row in F)}
    keys=[]
    pure=set()
    for j,row in enumerate(F):
        h=frozenset(v for v in row if abs(v) in H)
        lo=set(row)-h
        if lo:
            keys.extend((j,v,h) for v in lo)
        else:
            pure.add(h)
    for b in product((0,1),repeat=3):
        def hit(t):return any(b[abs(v)-1]==(v>0) for v in t)
        decoded=all(hit(h) or any(hit((v,)) for i,v,_ in keys if i==j)
                    for j,_,h in keys) and all(map(hit,pure))
        assert decoded==all(map(hit,F))
        count+=1
print(count)
```

