# D97 · A consequence if many errors require too large a horizon

D, Cycle 97 for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary v1 and actual table e of raw length m. Count formula words rather than supplied assignments, permitting any verifying answer through (n+2)² inclusive. D97a concerns T=PV₁. D97b is external finite mathematics. D97c explicitly changes the relation.

## D97a · PI-118 audit

I pass [PI-118](../../proofs/unknown95.md) including the internal assertion. A failed pullback for valid e, represented b≥0,k≥1 or a superpolynomial term bound would overturn this review.

The witness description can store a raw length in ceil(log₂(3b+2)) bits and pad the raw pair to 3b+1. The empty conjunction and its empty assignment use a one-bit pair. A fresh variable on the compiled query is indexed strictly above the greatest occurring name, including if no names occur. Repetition can ensure length above b. Using ceil(log₂ k) sign bits on additional occurrences in a final tautology gives k distinct words at equal length even when k=1. All versions share all satisfying assignments on their common variable range. A success of e on any version therefore supplies a miss on the original table outside the stored list, with the required b bound.

If all copies fail, the query might be unsatisfiable. [D94d](cycle94.md) then supplies a miss outside the previous list conditional on an actual miss of the patched table. A short one certifies every failed version, and a long one is already enough. No query failure was used to infer unsatisfiability. In the full-list branch U=e causes no difficulty because the pullback may ignore its final argument. The supplied b,k are unary, and the selected pairs retained between calls have a fixed bound independent of query length. Hence fixed polynomial loop invariants with only bounded explicit scans suffice by the [PI-89](../../proofs/induction65.md) conservation argument. In particular the failure of internal collection of the exceptions does not invalidate this branch. The final iterated bound uses a supplied horizon array internally as stated. One-call generation here does not supply a common polynomial for that iteration.

## D97b · Sparse misses still force uniform simulations on robust intervals

Define Many to mean that some fixed C≥1 gives **every** valid e and integer k≥1 at least k distinct formula errors through (m+k+2)^C. Suppose Many fails. Then on one common robust set S the following hold eventually for each fixed rational 0<δ<1 and integer A≥1.

* One hint of at most h=floor(n^δ) bits suffices for a deterministic external algorithm finding a satisfying answer to every positive v1 word of length N≤n^A. The algorithm verifies all outputs and takes time O((h+1)²(N+log(n+2)+2)² polylog(n+2)) after the hint is supplied in usable form.
* Every fixed PH predicate has a polynomial referee with two h+1 bit hints and one hint winning on either side on all inputs of length n. The one-competition canonical preparation of [PI-90](../../proofs/intervals69.md) applies to the first short hint whose **external algorithm** solves every positive through n^A, with the same preparation charges. It does not certify a native quadratic table solving that whole range.

A failure of these conclusions under the stated negation of Many falsifies the result. No failure of PB (the polynomial bound on a first miss) is assumed. This is the change relative to PI-90 and [D69](cycle69.md). Compare [Fortnow and Santhanam, §2](https://arxiv.org/pdf/1012.2034#page=3) for robust simulations.

**Proof.** For arbitrarily large i take e,k with fewer than k errors through z^(4i³+3), z=m+k+2. We can require arbitrarily large z at each stage, by increasing the exponent first. Indeed if one fixed e has only finitely many errors, take the same e and unbounded larger k. Otherwise every finite set of bounded z is eventually excluded. Take disjoint intervals [z^(2i),z^(2i²)] with i increasing. Their union S is robust. Eventually on S both m,k≤h, and n^A+O(log n) is below the error horizon.

Use e as hint. For a question of length N form h versions by appending one tautological clause on **name 1**, containing both signs followed by ceil(log₂ h) further occurrences encoding the variant number by sign. If the old formula has no names, add one answer bit. Otherwise the same names suffice. If positive, at least one version is answered because the variants are distinct and there are fewer than k≤h errors in range. Simulate all h versions to their actual deadlines and verify an answer projected to the original length. A fixed multitape interpreter can scan the h-bit table per update, simulating each work head on its own tape and carrying the state on a scratch tape. Rewinding and capturing output are included. Parsing and verification by repeated scans fit the displayed time. Supply h once in binary or compute it from binary n with polylogarithmic overhead.

For clarity on the stronger conclusion, replace native evaluation everywhere in PI-90's referee by this explicitly clocked external algorithm with the same n,h parameters retained at every query size. Adequacy through N now means success of this algorithm on all positive words through N. A failure is still an NP witness, using the actual positive pair and deterministic simulation. All fixed predicate and failure tests remain polynomial, so choose success horizons successively as fixed powers of n. An adequate first hint cannot be displaced, and an adequate second exposes any deficient first. For canonical preparation, row u beats column v if v fails to show a fault of u through the intermediate horizon. A cover hits the genuinely adequate column, so a row solves through the intermediate horizon. Use all returned rows to test the others through a lower horizon sufficient for the PH prefix-extension tests asking for an adequate hint through n^A. A survivor exists and all survivors are correct through that lower horizon. Thus the same cover preparation and minimization give the first adequate hint. The comparison only changes a polynomial-time predicate, leaving hint widths unchanged.

Consequently the absence of this robust simulation suffices for Many. P ≠ NP alone has not excluded it. The [D69b](cycle69.md) robust hard intervals use logarithmic hints and may occur on other lengths.

## D97c · Sharp obstruction to using only the window guarantee

For every m≥2 consider the artificial relation with one input 1^m and one legal answer 0^L at each L=m^(2^j), j≥0, and no others. Membership is polynomial time by squaring with a cap. The first answer has length m. For every unary b and k a deterministic algorithm outputs one answer strictly above b through (m+b+k+2)² by the same repeated squaring, in polynomial time. Set U to the identity and ignore the supplied answer in V. Even arbitrary explicit blacklists can be avoided by taking b to be their total length. The checks, termination and lengths use only bounded arithmetic on binary counters and polynomial scans. Yet for every C and k=m, through (m+k+2)^C there are only O(1+log C) answers for large m. Indeed 2m+2≤m² for m≥3, so an eligible answer requires 2^j≤2C. This relation satisfies the output and one-call requirements alone and violates Many. It gives no countermodel with SAT syntax or native universal execution. The next test must exploit additional structure such as a means of representing many corrections inside a smaller native program.

Run this Python 3 fence with assertions enabled. It checks the countermodel window and count and the distinct equal-length sign labels.

```python
count=0
for m in range(3,35):
    for b in range(256):
        a=m
        while a<=b:
            a*=a
        assert b<a<=(m+b+2)**2
        count+=1
    for C in range(1,13):
        a,j=m,0
        while a<=(2*m+2)**C:
            j+=1
            a*=a
        assert j<=(2*C).bit_length()
for h in range(1,65):
    labels={tuple((i>>j)&1 for j in range((h-1).bit_length())) for i in range(h)}
    assert len(labels)==h
print("D97",count)
```

Expected D97 8192. These checks do not test cofinality or the unbounded simulation.
