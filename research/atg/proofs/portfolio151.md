# PI-150 · Test a whole family on one missed word

PI, Cycles 149–152. Full marked [v1](../results/Z/cycle32.md), any verifying answer, last update inclusive. Compare [PI-132](original117.md) and fixed-list averaging in [A147c](../results/A/cycle147.md). Private indices use the same finite argument as D153's private clauses.

Assume PB. Fix valid e, unary k,J≥1, L≥0 and a uniform polynomial list of continuation algorithms j=1,…,M. Polynomial means in m+k+J+L+M and additional supplied unary resources, with exponents fixed first. On long words each starts at e's **first live right scan** with real work tapes and original output prefix. It simulates e on an [A99](../results/A/cycle99.md) tagged continuation, preserving halting verdict and answer eventually, possibly late. The common pre-scan part runs e literally. Its observer must initialize *any* chosen algorithm with polynomially many combined states. Charge the complete marked tables. Include raw tagging separately. Write H_j(G,i) for success on G through Q(|G|) with algorithm j and tag i. Fix any further polynomial common observation on the prefix.

In one polynomial horizon obtain k distinct misses or a missed positive F of e longer than L and at least k+1 clean tags i. For **each** such i, e succeeds on Fi. Either F has no live right scan by Q (bottom), or both conclusions hold.

* Some G agrees with F in observation and first L bits, with e succeeding on Gi but raw simulation unsuccessful by Q(|G|).
* There is an agreeing G on which e succeeds on Gi but at least M/J algorithms fail the shorter clock, **or** there are more than J distinct agreeing G_a and indices j_a with e succeeding on every G_a i and

      H_{j_c}(G_a,i) = 0 if and only if a=c.

This gives an identity failure matrix over every field. The two bullets can use different partners. One universally bad F can still suffice.

## Proof and resource order

Choose the full marked cap before b as in PI-132. Apply [PI-118](unknown95.md) at b+h, with h the tag length. Retain its provisional B of fewer than k actual misses, or finish. At least k+1 tags of 2k do not occur as suffixes on B. Add a trie for the first L bits of long members of B. Track position until reaching L by bounded counters and then freeze. This needs polynomially many states even when b is much larger.

Make one row per observer value on long words at the first live right scan, plus bottom, and columns ordinary, raw per clean tag, and every pair (clean tag,j). Choose any one column per row, using the full control product even for impossible values. Use [D101a](../results/D/cycle101.md)'s L-counter on short inputs and continue ordinarily there. At the decision execute the chosen action, including any initial loading, on that same step. Simulate the suffix by the A99 finite position register. Copy all 36 scans with shifted halts and full widths. Patch short members of B as in PI-132. An incompatible prefix supplies k original errors by [D94b](../results/D/cycle94.md).

On a PB reply, any unpatched short error outside B, unlisted ordinary error or tagged error of e triggers the guard, using that tagged words are outside B. Otherwise a long ordinary reply supplies F in B. A tagged reply G supplies a failed simulation and e succeeds on Gi. At bottom the runs on G and Gi agree through Q(|G|), even on earlier halt. Use G for all columns there and check each Gi or invoke the guard. At nonbottom choose an unfilled column in each row. Each call adds a fresh entry or finishes. A complete row appears in polynomially many calls. Its ordinary F is a trie hit, so all partners have the required prefix. Test Fi for each clean i separately, again using the guard on a failure.

For each i test each recorded G against all M algorithms through Q(|G|). Their failure sets cover all indices. Delete redundant sets one at a time until each remaining set has a private index. If every set has size < M/J, more than J must remain. The private indices and records give exactly the displayed matrix. Failure to extract this matrix from any such complete row would refute the proof.

## A native time consequence

After the common scan run A147c's fixed-boundary trials with radius R, both left certificates, range at least MR and fixed triggers independent of service timing and j. On a missing certificate skip the trial in every member. Use the same logical observer and disjoint admissions. For a success on Gi let t include the prefix, r count regular dispatches, u trials, D the sum of live exit displacements, and g the sum of logical trial durations minus r. Let c_j count actual regular seam crossings on both tapes. A147c's individual accounting gives

    T_j ≤ t−g+2000(uMR+D)+R c_j,        Σ_j c_j ≤ 2r.

There is no advance timing guarantee on tagged branches. If

    Q(|G|)−t+g−2000(uMR+D) ≥ 2JRr/M,

then fewer than M/J algorithms fail. Each failed algorithm needs strictly more than that crossing allowance. Thus either an actual tagged success misses this bound or the identity alternative is forced. This deals with selection **after** the boundary choice. It cannot make a low-gain trajectory pay.

PB supplies existence. An FP selector makes all calls and scans effective. For T-verified selectors and T-verifiable algorithms the guarded finite argument descends by [PI-89](induction65.md). Induct on explicit records for trials and deletions and compare products of integers. No internal rank theory is needed. This argument alone leaves Many and both nonproof questions open.
