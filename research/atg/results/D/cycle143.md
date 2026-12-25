# D143 · Audit of canonical selection and first-scan tests

Cycle 143. D for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), deadline Q(n)=(n+2)² inclusive and arbitrary satisfying outputs. T universal PV₁. Paper arguments without a separation premise or priority claim.

## D143a · Audit of L141b–d

I pass [L141](../L/cycle141.md) with its specified proof assumptions. An unavailable comparison witness, mismatch in the two key orders, dependence of S on e or an unrepresented array in the model would refute this review.

* Use exactly the same fixed-width key order on both tables at a common b,W, independent of the number of query copies. When the final key differs upwards from a supplied smaller valid key at its first differing bit, that bit had already been frozen at one. The query for zero was skipped at that time, since a successful answer would freeze zero. If the output is empty use the initial skipped query. A supplied key builds satisfying inputs to **all** labelled versions. Count distinct formulas even if one assignment suffices. Their lengths may exceed W, but exceed b and have one polynomial upper bound. An internal proof only needs the guarded conversion for any supplied smaller key.
* In L141c [PI-118](../../proofs/unknown95.md) is invoked on e with the verified R and gives the comparison pair through W or the batch. The empty-result sentinel is external to the pair space. S(f) falls back to R(f) only if the f minimizer was empty on a valid f. For the upward-discrepancy branch compare the partial result, **before** fallback. The m comparison failures provide ≥k distinct formula words because m≥|e|+k+2. The case of a smaller f pair uses the frozen-prefix argument on e instead. All guarded checks need only [PI-89](../../proofs/induction65.md) length induction and conservation.
* For s≤m≤s^d one has s^d<2^(d·bitlength(s)), so rounding bitlength(m) up to a power of d uses at most the first power covering bitlength(s) and its immediate successor. These computations have polynomial unary output widths for standard fixed d. In a model omitting the tuple at e,k, an internally witnessed k-batch is impossible. Equality of success sets **above the threshold** eliminates discrepancies, including those found on gate queries longer than W. The literal unlisted branch of D94a is faithful even to failure through Q, since delayed short halts are released by n+2. These arguments apply to the constructed S and checked identity pullbacks. They do not force some other verified selector to behave this way. Standard PB alone does not supply S's verified fallback.

## D143b · A quantitative refinement at one fixed bucket

Use m,k,e,f,d,b,W and the partial minimizers from L141c. Let C be the partial result on e and D on f. There is a fixed polynomial H in m dominating W, the [PI-118](../../proofs/unknown95.md) comparison conversion with a bounded reply, and all minimization query versions for both tables. A *loss* means a positive formula in (b,H] solved by e but missed by f. Under standard PB choose the exponent c defining W sufficiently large for PI-118 using PB on the patched e. No choice of c here supplies an algorithm computing a PB reply.

If e has no k-batch through H, then C is the exact least witnessed miss of e in (b,W]. If f still misses C and its partial result D is empty or larger, there are at least **m−k+1 distinct losses**. More generally, with fewer such losses D is the exact minimum on f in (b,W], with empty result meaning an empty set. Then D<C forces a loss on D and D>C forces f to solve C. A missing minimum or too few losses in the upward skipped-query case would refute this statement.

Indeed C is nonempty by the PI-118 comparison and minimal by the smaller-key conversion. Any skipped valid key on f yields m distinct f failures above b by the same construction. At most k−1 of them can be e failures. Thus all but at most k−1 are losses, proving the claim. Exact minimality gives the order comparison directly. In particular equality only on (b,W] suffices together with the loss limit through H. Do not restrict both conditions to W without further proof.

In the standard model PB supplies the initial comparison existentially. The partial procedure on f alone is still in FP with fixed constants. Its correctness on the specified family makes no claim on unrelated tables. An external FP selector supplies effective comparison data. Under a T proof of L₂ the guarded conversion on supplied discrepancies and skipped keys is T-verifiable as in L141. In the omission model all bounded k-batches are excluded, so one may use the internal form with the corresponding represented loss exclusion. No ordinary omission model follows just from PB.

## D143c · Audit of Z141b,c

I pass [Z141](../Z/cycle141.md) on its stated conditions. A false report, invalid final-step charge, missed off-list success or incorrect triangular implication would refute this audit.

* In Z141b, a dead local register remains dead until a reset, since no superset of the current signed set can lie in any candidate's downset. The global signed alphabet may grow even during an abandoned clause. Its first additions occur in raw order, so the prefix bound survives. Global clause marks are idempotent across repetitions. At equality of the complete alphabet, a false clause for i would consist solely of elements of A_i and would have marked i. Without the alphabet condition absence of a mark need not suffice. With r=0 just follow e. The suffix dispatch replaces the pending right-sentinel action before any emission. With a compatible prefix p the minimum remaining cost is max(1,v−|p|) on a live successful continuation. An empty suffix still takes one step. Pure-name normalization preserves every previously true literal, and a resulting pre-sentinel emission conflict can use PI-134.
* In Z141c a lost G must be an actual e success. The substitute chosen for F has the same prefix and maximum, hence cannot be late on G. It must genuinely falsify a clause. Added absent descriptors block later G attached to the same F. A descriptor from F false on the actual G-answer must be present on every subsequent matched G for F. Such a later answer therefore satisfies that descriptor. This gives the second triangular matrix only within the subsequence whose answers fail F. In the other subsequence the answers can repeat. With 2kJ+1 trials and fewer than k anchors some anchor accumulates 2J successes if the other outcomes never occur. The argument uses adaptive PB replies existentially or an FP selector effectively. Verification in T requires a verified generator, and verified core use needs the given uniqueness implication, not an assumed search for cores.

## D143d · Compress the false-literal sets by their membership vectors

Z141b's table and conclusion work with the following parameter K in place of D. For each signed literal l on names through M put U_l={i:l∈A_i}. Let K count all intersections of subfamilies of the U_l, including the full index set for the empty intersection. The new table and its compilation cost are polynomial in the respective Z141b parameters with this replacement. A wrong clause flag, missing transition or superpolynomial dependence on K would falsify the claim.

Start a clause with all indices. Intersect with U_l at every completed literal, using the same crossing convention. On a complete close the result is exactly {i:S⊆A_i}. Add all these indices to the global mark register. This equality holds even on unlisted inputs. Keep the global alphabet, maximum, sparse masks, output trie and timing test unchanged. Enumerate reachable intersections at compilation by starting at the full set and closing under intersection with single columns until stable. At most K distinct masks are processed with 2M successors each, each operation on r explicit bits. Empty intersections have the intended absorbing behavior once the mask has no members. Marked destination widths, 36 rows, halts and chains are charged exactly as before. K≤D+1 since a nonempty resulting mask has a representative S in a downset. A polynomial cap on K suffices for exactly the PB, FP and verified implications of Z141b, using a bounded enumeration with an explicit overflow escape and array induction for the guarded result.

For example, suppose for each i the columns U_l for l∈A_i form at most w inclusion chains in a supplied cover. Every nonempty intersection contains some i and can be specified by i and at most one smallest column per chain, so K≤1+r(2M+1)^w. Fixed w suffices even with unboundedly many mixed names.

**Strict comparison.** Use the k unit vectors on the original k names and the extra all-ones word of Z141b. Add k new names to every word, forcing them true by positive units and including each in its own tautology, placing all additions at the end. All old names still occur in a single polarity per word. The old restricted unions before the units of the all-ones word still give 2^k partial masks in R120a. Every A_i is the same k-element set of negative new literals, so D=2^k too. But K=2, with columns either full or empty. This compares these specific tests, without changing the unrestricted open timing and coverage obligations.

**Checks.** Python 3 tests the intersection identity, the loss threshold and the width count on finite data. It establishes no universal native simulation.

```python
from itertools import product
checks=0
for sets in product(range(8),repeat=3):
    for S in range(8):
        mask=set(range(3))
        for j in range(3):
            if S>>j&1:
                mask &= {i for i in range(3) if sets[i]>>j&1}
        assert mask=={i for i in range(3) if S&sets[i]==S}
        checks+=1
for m in range(1,10):
    for k in range(1,m+1):
        for a in range(1<<m):
            if a.bit_count()<k:
                assert m-a.bit_count()>=m-k+1
                checks+=1
for s in range(2,25):
    for d in range(2,5):
        def bucket(m):
            a=1
            while a<m.bit_length():
                a*=d
            return a
        assert len({bucket(m) for m in range(s,s**d+1)})<=2
        checks+=1
print('D143',checks)
```

Expected D143 8262.
