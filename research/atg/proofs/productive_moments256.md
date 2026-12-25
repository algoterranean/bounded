# PI-172 · Cross-certified tensor relaxations of actual production

Cycle 256, PI, proposed paper theorem for independent review. [PI-171](productive_tensor247.md), [G250](../results/G/cycle250.md), [Z240](../results/Z/cycle240.md). The issue is uniform access to the actual public-exit predicate of the verified branch routine A. No native machine modifications, no claim that these certificates exist for A, and no independence claim.

## PI-172a · Joint relaxations can be accurate when each is exponentially wrong

Use G250's deterministic trace Boolean-factor product for F_N(x), whose full satisfying auxiliary wire assignment is unique for each accepting source. For j=1,...,d, supply retained-factor sets K_j and checked low-frontier-width schedules in a **shared physical source-bit order** (auxiliary wire introduction orders may differ). Construct integer nonnegative tensor trains

    T_j(x) = sum_y prod_{g in K_j} R_g(x,y) >= F_N(x).

For a designated j=1 and each omitted factor g in D_1, also construct the train

    V_g(x) = sum_y (1-R_g(x,y)) prod_{h in K_1} R_h(x,y).

The G250 additive arity bound applies to this full *source tensor*, not just a scalar sum: keep the omitted factor's variables from their original introduction to the end, then evaluate its complement; this does not change source order. Each additional frontier size is at most the constant gate arity a. All factors and integers are explicit and charged. Assume the product of train bond dimensions is polynomially bounded uniformly in N, both for the T_j and when T_1 is replaced with any V_g. A fixed number d and logarithmic widths suffice; larger d is permitted only if this actual product bound and construction cost hold.

Define the pointwise product U(x)=∏_j T_j(x), and the cross-violation moment

    W = sum_x (sum_{g in D_1} V_g(x)) prod_{j=2}^d T_j(x).

Both are computed by Kronecker products of corresponding physical matrices in their common source order; sum the two slices at free source coordinates. W is exactly computed by summing the individually contracted V_g products, avoiding the need to build a train for the sum. Integer bit size is polynomial in the entire charged descriptions because product path counts have bit length at most d times the total number of wire bits plus log |D_1| and similar polynomial encodings. No unproved tensor decomposition is assumed for these explicitly derived surrogates.

If a uniform generator constructs these schedules and the **cross moment** W is at most a fixed polynomial B(N), there is an FP productive-source finder. Indeed U(x)≥1 on every accepting x. At every false x, uniqueness of the full trace implies every K_1-consistent valuation must violate some omitted constraint, hence Σ_g V_g(x) ≥ T_1(x). Thus

    Σ_{x:F_N(x)=0} U(x) ≤ W.

Depth-first prefix first-moment contraction of U prunes zero counts and validates every reached leaf via A. At each depth at most W disjoint nonzero prefixes contain no productive source, plus at most one productive prefix on the active path before success; count at most 2(m+1)(W+1)+1 prefix tests including pruned nodes. Nonempty productive support guarantees a validated leaf. On a nonproductive width all visited positive prefixes fall under the same bound. Impose a polynomial cap based on B and reject an observed W>B. Every returned record is independently checked. Apply Z240 under productive-width density to conclude SAT∈P; under P≠NP and the uniform certificate hypothesis one obtains robust holes of the actual verified branch producer. No global first selector or model construction follows from robust holes.

The assumptions do **not** require each relaxation separately to have small error. Example: deterministic gates compute conjunctions of zero indicators in the first half and second half of an m-bit source, and the full acceptance relation requires both output flags 1. All gate truth relations are retained in both K_1,K_2. K_1 imposes the first flag only, K_2 the second only. Their individual G250 error budgets are 2^{m/2}−1, exponential for even m, while both are logarithmic-frontier (in fact constant width) in shared raw source order. Their product is the exact all-zero singleton, and W=0: every K_1-only violating source is excluded by K_2. Thus the cross-moment criterion can certify access even when either separate diagnostic rejects. This toy does not claim that A has a corresponding decomposition.

**Limits and falsifiers.** Product rank depends on a common physical order; multiplying trains with incompatible orders does not justify a small bond dimension. W can be very large if shared false sources survive or if accepted sources carry many invalid auxiliary completions. Distinct relaxation copies have independent auxiliary assignments; the union of retained constraints covering the original factor list does NOT imply that their projected supports intersect exactly. We use the computed cross-violation budget, not that invalid inference. If the actual source tensor is not accessible by such schedules, this theorem has no conclusion. It addresses G250's acquisition premise by an explicit certificate richer than one relax-and-count bound, and must be tested against actual Z227 source structure rather than another unrestricted rank claim.

Finite control: `experiments/moments256.py` checks random projected models with unique full accepting trace, cross-mass bound and the complementary exponential false-support example. It is not a proof of independence or native machine formalization.
