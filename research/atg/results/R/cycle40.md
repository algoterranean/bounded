# R40 · Constructive dense recovery

R, revision 1. Proposed proofs for independent PI and A review. External results for v1, with no hardness hypothesis. Dependencies are [R12a](cycle12.md), [R32a](cycle32.md), the dense scale of [R36a](cycle36.md) and the reset method of [R38b](cycle38.md). All algebra is binary. The two constructions below use different payloads. Both reach a fixed multiple of m² and use deterministic polynomial time outside the native machine when given the indicated data. Neither assumes an oracle.

## Schedule and interpretation

Fix a positive integer J. Write w=⌊log₂ q⌋ for state count q, and m=Θ(qw) for raw table length. Set U=w+⌊log₂ w⌋−b, for a sufficiently large fixed b. Give every scale 1≤t≤U exactly J groups. Each group has M=2^t output bits. At length n>⌊w/4⌋ use t=min(U,⌈(log₂ n)/2⌉). Order the distinct variable names increasingly, assign seed bits to these names and fill the gaps with zeros, as in R32a. A seed is acceptable if this gives any verifying output. More names than seed bits cause rejection. Since 3u(u+1)/2≤n for u distinct names, the padded projection of every supplied witness is acceptable throughout n≤2^(2U)=Θ(m²), and also on longer formulas with u≤2^U.

## R40a · Ordered mixed dependence

For every sufficiently large q there is a polynomial-time family E(X,Y) of valid q-state tables with two free bits X_i,Y_i per output position i, across all scales and groups. Write N=J∑_{t=1}^U 2^t. For **every** linear order ≺ of the N positions and **every** list of scalar predictions

    P_i(X,Y) = F_i(Y) + ∑_{j=1}^N B_ij(Y_{≺i}) X_j,

there exists **one** X,Y such that no verified failure on E(X,Y) has an acceptable predicted group at its scale. All F and B are arbitrary Boolean functions of the displayed variables. The order may interleave groups. For explicitly supplied orders and polynomial-time evaluable functions the pair is computable in polynomial time in m. Negation for this family gives arbitrarily large q with qualifying lists covering some verified failure at every payload, or a failure of the construction on the stated explicit data.

The native trial for a group uses the coordinate products H_i=X_i Y_i. Reindex rows and columns simultaneously by ≺. Solve all equations H=P together. In row i of B, every coefficient is known once the earlier Y bits are fixed. Choose Y_i so the leading i by i minor of

    D(Y) = diag(Y) + B(Y)

has determinant one. Its determinant is affine in Y_i with slope the previous leading determinant, initially the empty determinant one. Future choices cannot change any entry of this minor. After N steps solve D(Y)X=F(Y). Gaussian elimination even from scratch at each step costs O(N⁴) field operations in total, plus function evaluations. Every group now agrees. The trial cost below precludes any verified failure with any such acceptable group.

In particular arbitrary affine predictions on all free bits admit a deterministic **dense** construction. Arbitrary functions of Y can influence the additive term, even from later groups. Coefficients of X may depend on earlier Y only. Already the scalar prediction 1+X₁Y₁ defeats this trial for every payload. This example concerns agreement, without producing a verified failure.

## R40b · Learn the order on actual calls

Fix d≥1. Restrict the preceding predictions to total degree ≤d in multilinear form. Neither the order nor the predictions need be supplied. For any FP responder and FP rule reporting a group and an acceptable seed at the current scale, a deterministic polynomial-time experiment on all sufficiently large q produces a miss, abstention, invalid report or an explicit certificate that **no single order and such polynomials fit the reported bits on the actual calls**. Reports may depend on previous raw calls. The number of calls is at most

    1 + JU D,     D=∑_{a=0}^d binom(N,a) + N ∑_{a=0}^{d−1} binom(N,a).

Negation would allow valid reports avoiding all these outcomes for this experiment at arbitrarily large q. With J=1 take the actual witness projection, abstaining only for too many names. The conclusion permits the responder to change formulas freely.

Keep a sample separately for each group. Its row at X,Y consists of all pure Y monomials through degree d and all X_j times Y monomials through degree d−1. Include the constant. To fit the past start with no positions placed. Place any remaining i whose reported bits in its group's sample are interpolable by the pure columns and mixed columns whose Y indices are all already placed. Solve the linear system, save the coefficients and repeat. Placement only enlarges the columns available to other positions. If stuck, output the nonempty remainder S. For each i in S give an XOR of sample occurrences in its group annihilating all eligible columns yet giving one on that bit of the reports. Such a certificate follows by row reduction and has even support. The earliest member of S in any proposed order would be allowed at most these columns, a contradiction. This verifies the obstruction without trying exponentially many orders.

If placement succeeds, use R40a to compute one agreeing pair and query its table. On a valid report the chosen group's predicted vector differs from the report, since the predicted vector was tried. Append to this group. A row independent in the full D columns increases the sum of ranks, bounded by JU D. A dependent row makes at least one reported coordinate inconsistent even with the full columns, since the old interpolant would force its value. The next fitting step must therefore stop before another call. Recomputing all systems after each call is polynomial for fixed d. Report lengths and response verification, including the quadratic clock, are polynomial for fixed FP procedures under the [PI-31](../../proofs/packing.md) transcript convention.

For d=2 this simultaneously tests arbitrary Y quadratics, all linear terms and a family of mixed terms with unknown order. Products of distinct X bits and unrestricted cyclic mixed dependencies are outside this result. The obstruction applies to the labels actually reported, without ruling out other choices of acceptable labels.

## R40c · Adaptive coordinate paths with linear read budgets

Fix also an integer C≥1. There is another polynomial-time family E(A) for the same schedule, with the following two properties for all sufficiently large q.

* Give each group an arbitrary deterministic prediction procedure with access to A by at most CM adaptive bit reads anywhere in the payload. Its M-bit label can be any function of the path. There exists one A excluding every predicted acceptable group on every verified failure. With polynomial-time explicit procedures the construction is deterministic polynomial time.
* For every FP responder and FP rule reporting a group, acceptable seed and at most CM payload coordinates on each verified response, a deterministic polynomial-time experiment in at most (J+1)^U actual calls gives a miss, abstention, invalid report or two calls at one group with different labels and identical values on every coordinate listed on the earlier call. No knowledge of other branches is needed.

The opposite would respectively give a covering list at every payload, or valid reports avoiding the displayed outcomes, for arbitrarily large q. The second conclusion falsifies an alleged path certificate on the observed transcript. A path to a leaf of a deterministic bit decision tree is such a certificate.

For each group choose an M by L binary matrix G with L=O_{C,J}(M) and weight of zG greater than 2CJM for every nonzero z. Give the group a private L-bit block a of A. Its sole trial is Ga. Even after freezing any 2CJM block coordinates, the remaining columns span the entire output, as witnessed by the weight bound on every nonzero linear functional. Thus the external algorithm can realize any seed by elimination without changing frozen bits.

For the first assertion start at zero. Process groups in increasing t. Evaluate the current prediction, freeze its reads and retain all earlier freezes. At scale t this fixes at most CJ∑_{u≤t}2^u<2CJM bits anywhere. Realize the predicted seed by altering only unfrozen bits of this group's private block. Every preserved path, including the current one, is unchanged by induction on its adaptive reads. Already installed trials are unchanged too.

For the second assertion query the current table, starting at zero. On a valid report in an installed group, all its listed bits from installation still agree and its old label is still a trial, so the new acceptable label differs. Otherwise discard records of strictly larger scales, add the new report's freezes and install as above. Discarded block values can remain. The vector of installed counts in increasing scale order increases lexicographically at each nonterminal call, with each count between zero and J. This proves the stated bound, polynomial because J is fixed and U=O(log m). Each installation is polynomial. This handles arbitrary nonlinear dependence on read bits. Even one parity read of an entire chosen subset is a different operation.

### Uniform matrix and native cost

Use a variant of the Justesen construction in [Rudra, Lecture 25, §§1–2, Proposition 2.1](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/lectures/lect25.pdf). Here is the distance proof with our parameters. Choose the least h≥32 with hQ≥128(CJ+1)M, Q=2^h. Then hQ=O_{C,J}(M). In the binary field of size Q interpret a row vector z, zero padded to h-bit symbols, as the coefficients of a polynomial f of degree below ⌈M/h⌉. Define zG as the concatenation of

    (f(α), α f(α))   for every field element α in binary order.

This binary linear map has length L=2hQ. For nonzero z fewer than M/h field elements give zero. All other pairs are distinct, since division recovers α. The number of 2h-bit words of weight ≤h/16 is at most 4^(h/16)(5/4)^(2h)<Q/4, by summing 4 to the negative weight. Thus more than Q/2 blocks have weight >h/16, giving weight >hQ/32>2CJM.

Use the first monic irreducible polynomial of degree h in binary order. Existence is the ordinary finite-field theorem. For completeness the roots of x^Q−x in a splitting field form a field of Q distinct elements. A root of degree e<h lies in a subfield of size 2^e with e dividing h by the tower law, hence e≤h/2. These smaller root sets together contain at most ∑_{e≤h/2}2^e<Q elements. Enumerating candidates and testing all monic factors through degree ⌊h/2⌋ costs O(Q^(3/2) poly(h)) steps. To compute Ga, scan the copied block once per output bit and generate the corresponding row of G by evaluating a single coefficient monomial via repeated squaring at each α. All arithmetic, exponent tests and counters per pair take poly(h) steps on a fixed multitape emitter. Including rewinds this is O(M² polylog(M+2)), with no assumed random access.

Both constructions use R12a with empty menu. Align each private string to words of width ⌊w/3⌋. Storage is O_{C,J}(2^U+w²), fitting the corrected R32a high device allocation for b large enough, since 2^U≤2^(−b)qw. Fix all padding. The emitter counts n, obtains w from bin(q), computes t and sums preceding aligned sizes as in R32a. Matrix block lengths require only the integer search for h on O(log(M+2)) bits. There are O(log(n+2)) scales through the current one. Pay O(w) per wide offset addition and per fresh word request, including address construction, for O(M+w) total read time. Here w≤4n, M≤2√n. Including framing, the named decoder and either the product or matrix computation gives T=O(n polylog(n+2)). Only the group index uses a message, of constant length s=⌈log₂ J⌉. Hence

    2^s(s+1)²(n+T)log₂(n+T+2) = o(n²/(log n log log n)).

This contradicts R12a for any verified failure admitting a tried seed. R12a pays for simulation, enumeration, resets, timeout and verification. Its short trie handles all smaller n. All fitting, response calls and linear solves are external. No native trial sees a predictor or a probe list.

## Review and controls

Check the ordering of coefficient dependencies, the distinction between group rows and scalar labels, the cap on retained reads and the cost of computing a transpose on sequential tapes. The [finite control](cycle40.py) checks the diagonal method for all two-row affine-in-earlier-Y coefficient choices and right sides, the greedy order test against brute force on three positions, and erasure resilience of a tiny illustrative matrix. Run from atg with Python 3.10+ and assertions.

    python3 -B results/R/cycle40.py

Expected and observed output was `R40 diagonal orders erasures 256 512 64`. The order test covers dependence sets forced by full-cube data. The erasure example uses a simplex code. Neither test verifies the asymptotic schedule.

These arguments leave [R36b](cycle36.md) for unrestricted quadratic predictors without an oracle open. The next test is a dense construction tolerating both X-X products and cyclic mixed dependence. No proof of H40-SQUARE or NoRef₂ follows. None of the restrictions on labels or certificates has been derived for unrestricted selectors.
