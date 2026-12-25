# Z110 · A simultaneous test against every competing implementation

Z, Cycle 110. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary full marked v1, arbitrary satisfying outputs and Q(n)=(n+2)² inclusive, T=universal PV₁. No separation hypothesis. Paper proofs for independent review.

## Z110a · Independent review of L108 and X109

I pass [L108](../L/cycle108.md) and [X109](../X/cycle109.md) with the changed-model warning for X109c. A false bound on total relations, failure of old-parameter preservation, or an early secret-dependent response on a protected computation would refute my review.

* In L108 the cut through old lengths includes every numerical predecessor of each new element it contains. Bounded formulas, including those with new parameters, agree with the saturated ambient model. The type for counterexamples to bounded witness widths has sufficiently few parameters. Any realization has the bounded input size, hence belongs to the cut, and all possible cut witnesses are excluded. Circuit construction then needs only the bounded solver from the omitted tuple. In the Dec case a proposed tuple in a cofinal extension lies below one old bound and violates a checked old exclusion there. Unbounded existential claims do not in general descend. For the distinction between initiality and cofinality compare [Oliveira §3.3](https://eccc.weizmann.ac.il/report/2025/041/download/#page=8).
* For [G108](../G/cycle108.md), the advancing work position is min(i,vᵢ) after i catch-up updates. A committed position is withdrawn upon retreat. All remaining lower cells still agree. The early queue size never needs to exceed H+2, including the incoming bit before release. The reentry exception is checked externally against the actual run.
* The shortest activating clause in X109c costs exactly 6j+18 bits. A later or longer search never returns even its first bit by this deadline, and negative check answers only require forbidding whole guesses on the secret coordinates. There are at most j stages contributing to the forbidden count for j. For j≥64 the cubic gap only increases. Later fixing all words outside the excluded sets realizes the earlier adaptive transcripts exactly. The copying program becomes perfect with the one-unit argument shift. This verifies the proposed barrier only with both changed services and added output conditions. In native SAT the bits at issue are unconstrained.

## Z110b · Minimum error count with a uniform challenger

For fixed valid e and positive unary k, let p≥|e| and b≥0 be arbitrary unary bounds. Count distinct missed formula words through raw length b. A single polynomial-time preprocessing procedure produces either a witnessed k-batch of e at arbitrary lengths or a valid table f of marked length ≤p, a number j<k and a list H of j distinct witnessed misses of f through b. In the second outcome there are two FP procedures with the following **T-verified open guarantees**.

1. Given any further witnessed miss of f through b outside H, produce a k-batch of e.
2. Given any valid g of marked length ≤p, produce either a k-batch of e or j distinct witnessed misses of g through b. In particular if g fixes h words of H, at least h of its returned errors lie outside H. Each such word is a success of f or immediately yields a k-batch by 1.

Every k-batch produced has lengths within a fixed polynomial in p+b+k+2, charging the complete input, trace and each auxiliary circuit. No selector is needed yet. Failure of either extraction on a checked input or excess cost would refute the claim.

**Proof.** Use [L99a](../L/cycle99.md)'s k tagged attempts with e as a polynomial SAT routine S, returning a verified solution or a failure flag. Retain the universal implication that **any** supplied solution to a failed query gives k e-misses by lifting to all tagged versions. This applies also to SAT encodings of polynomial predicates by [PI-89](../../proofs/induction65.md). No assumption makes the failure flag sound here.

For 1≤i≤k use S on the explicit gate question asking for i distinct errors of g through b. Write A(g,i) for the checked answer or failure. If A(e,k) succeeds we are done. Otherwise use S a second time on each of the k questions

    Is there a valid g of width at most p with A(g,i) failing?

This is a deterministic polynomial test once g is supplied. Encode the entire inner computation. If the outer question for k fails, e itself witnesses that false negative, giving a batch. Otherwise let j+1 be the first successful outer index and f its returned witness. A(f,j+1) failed. If j>0, every valid g either supplies j misses via A(g,j) or is a witness to the failed outer question at j, giving a batch. Apply this first to f to get H. For j=0 take H empty. Adding any further miss to H contradicts the inner failure via a supplied valuation and produces the required batch. All queries have fixed nesting depth two. Padding uses only polynomial widths and no size bound feeds back into itself. The open checks use gate evaluation, a scan for first success, array distinctness and the two lifting implications, verified by length induction and conservation as in PI-118. The [Z87b](cycle87.md) guarded rule thus supplies verified ePK printing for these implications.

## Z110c · Exact-clock consequence

Under PB choose b=(p+2)^C with the fixed PB degree. If no k-batch of e exists through the indicated polynomial, j is **positive** because f must miss through b. It is the exact minimum count among all valid g of width ≤p. One common H thus forces every such alternative fixing h entries to lose at least h actual successes, with explicit uniformly computed witnesses. With an FP selector, choose b covering its outputs. Even without any omission hypothesis, j=0 can now be replaced by a batch via 1 on the selector reply to f. A T-verified selector verifies this refinement internally.

Under PB and failure of Many one may take p=(|e|+k+2)^a at any fixed a≥1 on arbitrarily large bad instances, since the whole auxiliary bound is still polynomial. Thus for such instances any proof producing even a nonuniform alternative of width ≤p with a strict net improvement over this f through b would contradict the gap. This targets a single error gain with losses allowed. The size budget is rigid. The dictionary of [D94](../D/cycle94.md) may exceed it. [X102d](../X/cycle102.md) handles a supplied list of success-preserving programs. Here the comparator is optimized once against every competitor with a fixed size cap. Compare parent repository §572 on partial lists. No priority claim.

Reproduce inherited checks from atg with `python3 -B verify.py --lean`. These logical and asymptotic implications are not mechanized. PB ⇒ Many and both nonproof targets remain open.
