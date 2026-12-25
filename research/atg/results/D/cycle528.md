# D528 · Cyclic fresh-unit tags and a k-trial native wrapper

Cycle 528, D. Dependencies [D520](cycle520.md), [D512](cycle512.md), [D496](cycle496.md), [D480](cycle480.md), [D456](cycle456.md), [Z267](../Z/cycle267.md). Same original verified selector D, original serialized marked v1 e, all 36 rows, actual work origins, unit physical moves, unread append-only output, arbitrary genuinely verifying answer, inclusive original Q(n)=(n+2)^2. Two refinements: repeated forced tags eliminate the large clipped-rank transcript palette of D520, and an actual model-directed query need only test k designated vertices, irrespective of how many genuine positive targets are retained for actual old-source posttesting.

## 1. Repeated tags on an ordinary positive fixed-width raw cube

Fix C≥1, k≥1, and an ordinary precharged integer d≥1. Set M=2^d, K=M², h=2d(2C+1). The raw target width n', split widths L*,R*, N*=L*+R* and fixed known suffix λ are chosen exactly as in D520, with h adjusted to this value. Use the same nonempty eligible actual positive raw F=A B, raw width n and exact max name m. On the left put h/2 fresh signed units of names m+1,m+3,...,m+h−1; on the right put h/2 of names m+2,m+4,...,m+h. For tags x,y∈{0,1}^d, their signs repeat the d left bits and d right bits respectively in cyclic order. Use no dependent clauses or unproved positive instances. In numerical order, the forced final h answer bits are exactly

    (x_1 y_1 x_2 y_2 ... x_d y_d) repeated (2C+1) times.

Extend any genuine checking answer of F by these forced bits. Every actual verifying target answer has exact length m+h and forced suffix as above; its first m bits verify F. Different x,y give different positive raw formulas. Fix the same suffix tail for every target, exact old canonical width n', and same cut L*. The numerical guard

    U+(h/2)(3(U+h)+12)+231 ≤ min(L*,R*)

ensures both half residues can be filled by name-one tautologies for every eligible n≤U, regardless of actual split or m. All width/residue choices and K posttest budget precede the D call. In particular h may be larger than D520's number of fresh units but need not be the number of independent choices.

## 2. Long local append slice forces remote tag recovery

Suppose a time-independent weighted C-class model fits a subset of the actual original successful histories of these candidates. Record its ordered live incoming cut class transcript τ. A repeat of arrival class in the same direction at the same coordinate on a single successful deterministic model computation is impossible; it would repeat the event-start configuration and never halt. The resulting bound c≤2C on live cut crossings yields the exact D496 palette

    T_C = sum_{j=0}^{2C} (C)_{ceil(j/2)} (C)_{floor(j/2)}.

Terminal physical moves are not live crossings. Each actual fitted history has at most 2C+1 local visits. Since output is append-only and exact length m+h, allocate each of its h forced suffix bits to its departing event's side visit, including crossing-event appends. Some visit emits at least h/(2C+1)=2d forced suffix bits. Choose the first such visit, ordinal i (0 through 2C), solely from the genuine fitted history. Its last 2d appended bits are wholly within the forced suffix because no bits follow that suffix in a successful history. These bits form a cyclic rotation of the interleaving of x,y. This holds even for the local visit that spans the unconstrained prefix into the suffix or contains the accepting terminal.

Refine the transcript only by i and the final suffix progress modulo 2d, p∈{0,...,2d−1}, at the end of that visit. In particular this records neither cumulative pre-suffix output size nor the complete clipped output-rank list of D520. Given this phase, the known last 2d append bits of that visit encode every coordinate of both d-bit tags once, in a known order. Fix a refined group (τ,i,p). If the chosen visit is on the left, its actual complete local event records under the purported model are determined by x and τ: the raw left half is fixed by x, its incoming model class is fixed by τ (or the fixed initial class), and deterministic time-independent model replay supplies the same duration/append/move/verdict rows, with no dependency on the other half, absolute old elapsed or cumulative output. Thus for any fixed x the final 2d bits of this visit are fixed and decode one y. If the visit is on the right, the symmetric claim holds for any fixed y, using its identical suffix λ. These statements concern only observed successful record lists; the unclocked local replay is used to show equality between genuine fitted visits. There is no assertion that any unobserved mixed pair has an old success, or even that it fits.

Consequently each refined group contains at most M distinct actual successful tag pairs. There are at most T_C(2C+1)2d groups, hence any model fits at most

    B_C(d) = T_C (2C+1)(2d) 2^d

genuinely successful histories in this K-target cube. This bound avoids both the clipped-rank vector and the remote-coordinate degree estimate of D520. Exact phases only normalize the known cyclic block; no rank or source work-state reconstruction is assumed.

Choose d before the call by the finite integer inequalities

    k ≤ 2^(2d−1),
    2^d > 2 T_C (2C+1)(2d).

Then B_C(d)<K/2. Such d exists with d=O(C log(C+2)+log(k+2)); more precisely the second inequality requires only log2 T_C+O(log(C+2)+log(d+1)), not a factor proportional to C log h. Combining independently chosen minima for the two inequalities yields d=max(d_model,ceil(log2(2k)/2)). K is charged explicitly; fixed C and polynomial k, or ordinary precharged C=O(log S/loglog S) and polynomial k, permit fixed polynomial K in S. Unlike the D520 independent-bit alphabet, h grows as O(C d), a genuine tradeoff in canonical raw padding and h capture cost.

A useful equivalent zero-phase grouping: without p, a fixed chosen visit and fixed local tag has at most 2d possible remote tags, each a rotation-compatible extraction from the same known append block. The stated count therefore does not depend on acquiring p as a model-visible field.

## 3. Reduce genuine changed-query runtime to k designated trials

In D520 the model-directed W tried all K targets. Instead prechoose **any** k distinct ordered tag vertices of the cube (e.g. the first k binary pairs). This does not choose actual selector D responses. Compile the same D520/D512 normalized virtual source-model runner, but only for those k designated vertices. For actual n,s,m, each known interior block is explicit repeated signed units plus the exact residue pad; static summaries cover either entry side, class, exit, terminal and repeat at the *literal* known symbol sequence. The common λ remains fixed. Real F is read physically; on virtual known seam replay hold the physical departing cell, move at most one actual cell on opposite exit, handle empty B by adjoining the known blocks. The true original elapsed counter remains capped at H=Q(n'), and terminal equality is inclusive. Repeats on fixed immutable model configurations cannot occur on a fitting success. D512's C(n+6) event-start clock suffices. The two physical work tapes remain unary event clock and actual captured proposed output.

The actual initial raw sweep computes true n,s,m, classifies eligibility before large setup, and retains malformed/empty treatment of D520. Capture first n+h proposed bits, count all proposed append length, require exact m+h, run the actual F verifier on the first m, check all h repeated forced bits against the designated sign vector, and append only the projected first m genuinely verifying bits to the real output. A model-produced witness is not evidence of a matching source trace. Rewind/clear failed trial capture, reset physical clock and input, never append any unsuccessful trial bits. Virtual model transitions, counters and static literal known-block data fit polynomial finite state table extent in precharged n',U,C,k,h, with K only required for external posttest. Physical charge is O((C+1)(n+1)+h) per trial, including capture and checking all h bits, setup/cell movements, old-duration counters and real input verification as in D520. With n≥h, choose a fixed sufficiently large overhead constant and threshold

    T=O(k(C+1)+h),  T≤U.

The actual execution therefore completes all required trials in its own Q(n), without a scan of n' virtual cells or K actual trials. For a concrete machine table one charges the same integer linear coefficient bound as D520 per trial; the displayed order is not an extra independent clock. This wrapper only needs native trial tables for k vertices; the K raw posttests are a separate explicitly charged ordinary original endpoint operation.

Why those k suffice: after a genuine eligible W miss, if fewer than k of the entire K positive targets are original misses, then at least one of the designated k is actually an original success. A model fitting **all** genuine original successes must fit that designated success, and hence W would have verified and projected its genuine proposed witness, contradicting the actual W miss. For isolated selected histories outside the designated menu we do not infer that W would succeed. A mismatching W could still independently succeed by verifying raw F, which never causes a false positive. This gives a separate model-specific one-way miss certificate even without the coded count and preserves a meaningful model-directed query. The universal C-model obstruction below is stronger because it needs only the actual success collection and counting argument, not the selected hypothesis.

## 4. Actual unchanged D consequence

Submit the changed compiled W on the original seed/context to the same fixed verified D. A genuine eligible actual positive reply F and its supplied checking answer generate all K exact old-width positive candidates as in §1. Genuine raw W misses outside the declared short/eligible interval remain width escapes; there is no distributional assumption about D. Actual original posttests of all K at H=Q(n') via the ordinary TV0/PV1 endpoint Run or independently supplied complete traces give either:

* ≥k original canonical failures with their extended genuine checking answers and complete original failure traces; or
* >K/2 actual original successful histories that cannot all fit **any** C-class weighted event model, by §2.

In the second branch one designated trial is also a genuine original success and cannot fit the chosen W hypothesis, because W actually missed. The number of physical W trials is k, not K, so the eligible native threshold improves to O(k(C+1)+h), while K ordinary old-source posttests remain explicitly charged. This may enable an eligible width interval at fixed n' where the D520 K-trial interval was empty, albeit with larger fresh-unit width cost. Neither interval is guaranteed nonempty without its numerical precheck, and even a nonempty interval does not imply actual D returns inside it. No source trace follows from unmatched wrapper output or from an unobserved rectangular mix. No V0 trace totality, arbitrary source representation or bare P≠NP independence implication is asserted.

Finite control [coded528.py](../../experiments/coded528.py) checks a repeated-tag cube with d=2,h=12 using actual serialized successful native source traces, plus all phases of cyclic extraction and representative integer palette/physical-trial budget comparisons. The finite source is not claimed to have the hypothetical C classes or to be the original D's selected reply.
