# L141 · Canonical replies across different native repairs

Cycle 141, L for PI and Z. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Marked [v1](../Z/cycle32.md) with arbitrary satisfying answers and inclusive Q(n)=(n+2)². T is universal PV₁. Use the omission model from [L108a](cycle108.md) only where explicitly indicated. Paper proofs, no separation premise or priority claim.

## L141a · Independent audit of Z130b,c

I pass [Z130](../Z/cycle130.md) with the hypotheses on representation and CC. A need for simultaneous collection of a merely partial witness predicate, unrepresented permutations or fibers, decoding ambiguity or misuse of a standard cardinality bound inside the model would invalidate the audit.

* Choose a deterministic represented response for every seed by [L99a](cycle99.md). The image of this choice can be enumerated internally in fewer than k formulas in a model omitting Batch. One can drop unused colors or include them. Do not assume a uniform bound on seed widths across unrelated experiments.
* Failure of the conclusion for every color would give, for every one of the j indices, a represented width and a circuit violating it. The predicate is bounded after these witnesses are supplied. In particular it quantifies over lists of length 2j(a+1), representable in width polynomial in the **unary** a and parameters. CC collects this total relation. Once collected, inverse search and packet index selection are bounded, including for the last short packet by repetition. L99a supplies their circuits.
* First decode y and the label from the rank skipping c(y), then recover packet lengths in canonical order and read the fixed-width indices. This works even with repetitions among seeds. For j≥2, t=2j(A+4), the decoder's source has size at most 2^(A+t/(2j)) [N(j−1)]^t against target (Nj)^t. The ratio is ≤1/16 by the binomial bound (1+1/(j−1))^j≥2. The parameterized dual weak pigeonhole reduction from [Z121a](../Z/cycle121.md) applies. The j=1 case is immediate. These costs are polynomial in collected representations, with no advice bound for a native machine.
* The translate conclusion for a fixed verified selector follows on its actual checked responses. The blacklist obstruction at the end of Z130c only supplies a common **permitted** reply. The next results construct a verified selector that actually makes common replies.

## L141b · Detect and convert failed minimization

For every valid table f and unary h≥1, b≥0 and W>b there is one PV algorithm returning a witnessed f miss with b<n≤W or a distinguished empty result. Order the pairs by raw length, raw formula then answer, using a fixed-width injective key with zero padding. Treat the empty result as larger than every key. Given **any** strictly earlier valid witnessed miss in the same window, another PV algorithm produces h distinct f misses of lengths strictly above b. T proves both guarded implications. An earlier valid pair giving neither a skipped query nor h errors refutes this.

For a prefix of the fixed-width key, form the open query asking for a witnessed f miss in the window with this prefix. Compile by [PI-118](../../proofs/unknown95.md) and [PI-89](../../proofs/induction65.md) to h distinct formula versions of length above b. The gate predicate contains exactly the native frozen trace and verifying output test. Use tautological padding and equal-width final tags as in PI-118. Run f through Q on each version. On success decode a valid key extending the prefix. On failure of all versions mark the prefix skipped. No conclusion about its satisfiability is made.

Ask first for the empty prefix. If skipped, return the empty result. Otherwise maintain the returned key as an incumbent. At a zero bit retain it. At a one bit try its current earlier prefix followed by zero. If found replace the incumbent, else keep it. Freeze the current bit and continue. Every prior frozen bit is preserved. Hence any smaller valid key lies under a skipped prefix, by first divergence, or under the skipped initial query. Its pair supplies satisfying assignments for every version of that skipped query. These are actual distinct misses even when f returns an unexpected satisfying answer elsewhere.

All widths, gate sizes, h runs per prefix, ordinary acceptance checks and recovered assignments have fixed polynomial cost in |f|+h+W+2. Recompute a skipped query as needed. For the guarded universal proof check incumbents, frozen prefixes and the witness at the supplied first divergence by length induction on the arrays in S¹₂(PV), then use PI-89 conservation. No internally proved exact minimization or search oracle is used. The closest previous argument is PI-118's single failed family. Here a **smaller** answer also forces a batch after successful searches.

## L141c · One verified selector with a stable answer or a witnessed discrepancy

Suppose T proves L₂ and fix any standard integer d≥2. There is an actual T-verified PV first selector S on f **alone**, a PV reference procedure C on e,k,b and PV converters with the following T-verified guarantee. Take any valid e,f and unary k≥1 with m=|f|≥|e|+k+2 in full marked bit lengths. Let a be the least power of d at least bitlength(m) and b=2^a. One can return

1. k distinct witnessed misses of e, or
2. a positive formula of length above b where e and f disagree about success through the **same** inclusive clock, or
3. S(f)=C(e,k,b), a witnessed miss of both programs of length above b.

All lengths, including a possible discrepancy, are polynomial in m with fixed exponent depending on d and the supplied proof. Failure to supply the indicated polynomial conversions would refute the claim. Success refers solely to an accepted satisfying answer, so the two successful outputs need not agree.

**Construction.** Obtain a verified first selector R and the PI-118 on-input procedure yielding a k-batch on e or a witnessed e error through the interval b<n≤W, with W=(3b+3)^c for a sufficiently large fixed c. This bound uses |e|+k+2≤b. On input f compute m,a,b,W and run L141b on f with h=m. Use the result if nonempty, otherwise use R(f), with the invalid-program convention handled by R. This is S. It need not know e, k, the repair algorithm or the seeds. Computing b in unary is polynomial since a≤d bitlength(m). All output checks are T-verifiable.

For C run L141b on e at the same b,W with h=k. Use a distinguished empty value on failure. First apply PI-118 to e. Barring a batch its actual candidate in the window makes emptiness of C yield the earlier-key batch by L141b. So C is nonempty. Check C on f. Success of f gives case 2. Otherwise C is available as a valid comparison key on f. If the minimizer on f is empty or larger, obtain m long f misses by L141b. Simulate e on them all. An e success yields case 2, and otherwise the first k give case 1. If the f minimizer is smaller, test that pair on e. Success gives case 2, and failure gives a smaller key for C, hence case 1. The remaining case is equality. All conversions are explicit scans with fixed polynomial bounds and the open comparisons descend as in L141b.

**One-sided refinement.** If f preserves every success of e above b then case 2 can only be f solving C. Thus any difference in reply, absent a batch, actually repairs that one specified formula. The same algorithms work with an external FP refuter for standard inputs. A bare PB hypothesis provides no R. The L141b partial algorithm is still available, and a supplied PI-118 comparison witness suffices for its guarded uses.

## L141d · Obstruction on actual selectors, even with varying widths

Assume T proves L₂ but fails to prove Batch. In any omission model of [L108a](cycle108.md) at e,k let s=|e|+k+2. Allow any represented family f of valid tables with s≤m≤s^d. Suppose that above b(m) each has exactly the success set of e. Behavior on shorter formulas is unrestricted.

The selector S of L141c returns **at most two different pairs on the entire family**, and only one if all widths occupy a single bucket. Indeed if a₀ is the first power of d at least bitlength(s), then bitlength(m)≤d bitlength(s). Consequently the only possible a are a₀ and d a₀. The first two cases of L141c are excluded internally. Each output is exactly the corresponding reference pair. No external pigeonhole argument on nonstandard strings is required. Three different replies, or any difference within one bucket, refutes the claim.

For a native example take the literal [D94a](../D/cycle94.md) implementation with arbitrary compatible positive dictionaries on lengths ≤s. Pad if necessary by unused states to equalize widths at a polynomial bound, renaming both halts. Select d sufficiently large for the family. The simulation on unlisted inputs is exact except that a held halt may be delayed through at most n+2, within Q. Hence an unlisted failure cannot be repaired by that implementation. The selector returns a common genuine miss outside every dictionary, with identity pullback. Neither unreachable-state parsing nor common syntactic ancestry is used. For a single bucket every permutation leaves the actual reply unchanged, so **no nonempty seed list can be moved off this color**.

This shows a limit of arguments required to succeed for every verified selector on these families. Another specially chosen selector, a pullback changing the word, or a transformation actually solving C is outside the obstruction. A promising test is to repair C at cost within the same bucket while controlling every other long success. The upper bound W can far exceed the largest table in a bucket. This leaves PB ⇒ Many, direct PV₁ nonproof and NoRef₂ open. Compare D97c's artificial relation and the explicit-list lexicographic gap in the parent repository at `doc/s12_candidate_generation.md`, lines 308–321. L141b uses error conversion on actual native queries.

### Finite reproduction

Python 3, assertions enabled. Enumerate all subsets of three-bit keys and all skip policies indexed by position. The positive branch deliberately chooses the greatest witness. The test checks the skipped-prefix invariant only.

```python
from itertools import product
def best(S,fail):
    if not S or fail[0]: return None,[tuple(S)]
    x=max(S)
    missed=[]
    for i in range(3,0,-1):
        if x>>(i-1)&1:
            L=[u for u in S if u>>i==x>>i and (u>>(i-1)&1)==0]
            if L and not fail[i]: x=max(L)
            else: missed.append(tuple(L))
    return x,missed
n=0
for mask in range(256):
    S=[x for x in range(8) if (mask>>x)&1]
    for fail in product((0,1),repeat=4):
        x,C=best(S,fail)
        if x!=None: assert x in S
        for y in S:
            if x==None or x>y: assert any(y in U for U in C)
            n+=1
print("L141",n)
```

Expected L141 16384.
