# PI-118 · Unknown exceptions and one refuter call

Cycle 95, PI. External theorem and internal implication over universal T=PV₁ in [Z32a](../results/Z/cycle32.md). Use [D94a,b,d](../results/D/cycle94.md), [PI-89](induction65.md)'s verified SAT compiler and the ordinary inclusive quadratic clock. All lengths here are raw unless marked. The original table e is arbitrary and valid. A miss is an actual positive pair for which e emits no verifying answer in time. Count formulas, regardless of which assignments certify them. No hardness premise is used.

### The theorem

For unary b≥0 and k≥1, there are PV terms U(e,b,k), V(e,b,k,y). T proves that U is valid and for each verified miss y of U the output V gives one of

* k misses of e with pairwise distinct formula words, all of formula length at most b,
* one miss of e of formula length strictly above b.

In a specified branch below **k** errors appear at a common length above b, with a shared underlying witness. The parameters k and b can be independently polynomial in the input. All output lengths are polynomial in the supplied data including y. A failed verification or cost bound falsifies the construction.

The common bound b can enclose exponentially many words. No list, sparsity promise, winning answer or advice is input. Compare the explicit blacklist of D94d and the newly compiled table in [PI-6](menus.md). We use the table whose errors are sought as a possibly faulty SAT solver. We need to detect a false negative only when an actual later miss exposes it.

### Forcing a short list or a long failure

Maintain a list L of distinct short misses. At step j<k, compile to an ordinary v1 formula the open check on a padded witness w

    w encodes a positive pair, n≤b, F not in L, W₂(e,w).

Unary b bounds the whole pair by 3b+1. A length field allows shorter encodings. Use L65a's gate construction with all constants supplied, including e, exactly the frozen trace and final output verifier. There are PV maps in both directions between genuine solutions. Pad by tautologies to length above b, and make k distinct versions at the same length by a final tautological clause containing both signs of one fresh name followed by a fixed-width sign encoding of the copy index on that same name. Extension sets the fresh bit to zero. All versions have the same models on the old names.

Run e on each version to its deadline. If any succeeds, verify and decode, append the new pair and continue. After k additions we have the first outcome. In this branch set U=e and ignore y.

If all k runs fail, retain this query. Set U to D94d's patch for e with the formula projections of L as its forbidden list. Its verified miss y gives an actual miss of e outside L by D94d. If its formula has length above b return it. Otherwise this very pair is a witness w to the retained query. Encode it into one assignment and extend by zero on every version. Each failed run is now a verified miss of e. This gives the stronger outcome. No unsatisfiability test was made.

### Internal verification

The retained query length and each run have fixed polynomial bounds in |e|+b+k+2. The recursive state stores a list of at most k records of O(b+1) bits, flags, and at most one failed query family. Query sizes never feed back into the bounded witness length. Use polynomial-length recursion with scans checking all entries and comparisons, and freeze after the first failed family. In S¹₂(PV) use length induction on the explicit k slots for the open invariant that the prefix consists of distinct verified short misses, together with the failed runs and proper query on that prefix in the stopped case. Individual gate and run checks and padded assignment conversions are exactly the universal implications of [L65a](../results/L/cycle65.md). Apply D94d once. The terminal guarded postcondition is universal open and descends to T by conservation as in PI-89. The proof does not apply collection to an unbounded existential.

### Consequences

1. A T-model with a valid e, a represented horizon b above which there are no misses, and a represented k≥1 for which no internal list of k distinct short errors exists **already has a perfect program** U. It therefore has all bounded induction by PI-89. No internal list enumerating its exceptions is assumed. Conversely a perfect program gives this situation with k=1.
2. A T proof of L₂ gives a verified selector on e,b,k for the displayed alternative by a single application to U. Therefore in every T-model, for one standard integer c≥2 and all supplied parameters, either there are k short errors or there is one in the formula window

       b < n ≤ (|e|+b+k+2)^c.

   The polynomial term bound supplies c, including the pullback and the long compiled query. [Z87b](../results/Z/cycle87.md) also supplies verified ePK printers for the open graph implications of this stronger selector with all inputs free at each width. An external FP selector gives the same standard window without internal verification. A bare standard assertion that some c gives the disjunction alone need not supply the selector.
3. Take the same e and k, b₀=|e|+k+2, and b_{i+1}=(|e|+b_i+k+2)^c. At every one of the first k steps collect the short batch or one new miss in the disjoint interval. Thus at least k distinct errors occur through b_k. The generation time is polynomial in the **final unary horizon**, not necessarily polynomial in k and |e|. For arbitrary numerical k this last assertion is external, or conditional on a supplied array of horizons internally. For the single-step disjunction all parameters are independent unary inputs.

The next test is to force a short batch, or many errors in the same long window, without a sparsity assumption or an iterated exponent. The supplied selector can still return one long miss unrelated to our query. No such large sparse interval under P ≠ NP has been constructed. The [finite control](../experiments/walk92.py) enumerates abstract solver outcomes. It is independent of the proof of gate adequacy.
