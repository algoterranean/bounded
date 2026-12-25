# R36 · Simultaneous recovery against distributed nonlinear predictions

R, revision 1. Proposed proof for independent review by PI and A. External mathematical result in v1, with [R12a](cycle12.md), [R32a,b](cycle32.md) and the [PI-31](../../proofs/packing.md) convention for acceptable seeds. No complexity separation assumption. The proof changes the data and the fixed trial, keeping the compiler, two native tapes, arbitrary satisfying outputs and inclusive deadline. All logarithms are binary.

## R36a · A simultaneous match beyond affine lists

Fix integers d≥1 and C≥0. For every sufficiently large state count q we construct a polynomial-time family of legal programs E(A) with free binary payload A split into d+1 strings. Use either schedule below, with w=⌊log q⌋ and actual formula length n>⌊w/4⌋. Each group g=(t,j) has an M-bit seed and j ranges from 1 to J. The constants and decoder are fixed before q.

* Dense mode takes any fixed J≥1. Set U=w+⌊log w⌋−b with b a sufficiently large fixed integer, t=min(U,⌈(log n)/2⌉), M=2^t. Use the ordered named-variable decoder of R32a. Every verified response with u≤M distinct names provides an acceptable seed from its assignment. This includes every n≤2^(2U)=Θ(m²) for m raw program bits, since 3u(u+1)/2≤n. Longer responses are allowed.
* Small seeds use t=min(w,⌊log n⌋), M=t² and J=2^⌊t/4⌋ with any fixed PI-31 decoder. A seed is acceptable if the decoder on this formula produces any verifying assignment.

Give each g an arbitrary deterministic public-transcript protocol on A of depth at most CM bits. At each node one player speaks using the transcript and all strings except that player's own. At a leaf each player produces an M-bit share under the same restriction. The prediction P_g is their XOR. Local computation is unlimited and the protocols may be nonuniform. They see all groups subject to the indicated missing string. There are no additional shared data depending on A. In particular all degree ≤d binary polynomial predictions on A qualify with zero communication. Each monomial omits at least one entire string and can be assigned to that player. The shares can also use arbitrary polynomials on their available inputs, without degree bounds.

For **every** collection of such predictions there is **one** A such that every verified failure on E(A) has no acceptable predicted seed at its scale. Equivalently, a responder whose every verified return has a listed acceptable seed must miss at some A. Negation would require qualifying predictions at arbitrarily large q with a covered verified failure for every A on this family. The scale, formula and choice among seeds need no communication bound. In dense mode with J=1 one may directly take the response's projected assignment at its scale and arbitrary extensions elsewhere. If a responder always gives verified challenges within the horizon, these partial labels cannot all admit such extensions. This is a restriction on functions of the payload for the specified family, not a time lower bound for unrestricted responders.

### Product construction and quantitative proof

Set k=d+1 and R=(C+6)2^k. In each group reserve R independent tuples of inputs X₁,…,X_d,Y. Each X has M bits and Y has (d+1)M. Put inputs of the same role across all groups and copies into one global string. Regard bit i as the coefficient of z^i in an ordinary polynomial over the binary field. A native trial computes H_g by XORing over copies the vectors of M consecutive coefficients starting at index d(M−1) of

    X₁(z) ⋯ X_d(z) Y(z).

We show all equalities H_g=P_g can hold simultaneously. Use the repeated Cauchy–Schwarz method of [Lee and Shraibman, §8.2, Theorem 8.5](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/adi-book.pdf#page=112). For completeness, for a sign h on the k independent global strings and factors f_i bounded by one and each omitting string i,

    |E h ∏ f_i|^(2^k) ≤ E ∏_{ε∈{0,1}^k} h(A₁^{ε₁},…,A_k^{ε_k}),

using independent pairs in each role. Indeed take the expectation over the first string inside, discard its outer factor by Cauchy–Schwarz over the others and expand the square with two copies of the first string. The duplicated remaining factors still omit their respective strings. Repeat in order, which gives the displayed inequality. All averages here use independent uniform bits.

Take a vector ξ of output characters, one binary vector per group, and h=(-1)^(∑ ξ_g·H_g). Write S for the nonempty set of groups with ξ_g≠0. The product over the cube equals h evaluated on the XOR of each role's two copies by multilinearity. These XORs are again uniform independent. For one active copy put B=X₁⋯X_d. If B is nonzero, let j be its highest occupied index and i the least occupied index of ξ_g. The coefficient of Y at index d(M−1)+i−j occurs with odd coefficient in the dot product. This index lies in range. Higher occupied character positions would require terms above j. Hence averaging Y kills the sign unless B vanishes. The exact remaining probability is 1−(1−2^(−M))^d ≤ d·2^(−M), since a product of nonzero polynomials has nonzero leading coefficient.

Run only the active protocols, one after another. Each joint leaf is a product of local indicators, because all bits along its path are fixed. Multiplying by the predicted character at that leaf inserts one local sign per player, still missing that player's input. There are at most 2^(C∑_{g∈S} M_g) leaves. Independence over groups and copies on the cube side therefore gives

    |E (-1)^(∑ ξ_g·(H_g+P_g))|
      ≤ ∏_{g∈S} 2^(C M_g) (d·2^(−M_g))^(R/2^k)
      ≤ ∏_{g∈S} 2^(−4M_g)

once M_g≥(C+6)log(d)/2. Restrict the proof to scales possible for n>⌊w/4⌋, so their minimum tends to infinity. All smaller slots can remain allocated. The sum of the bounds over nonzero ξ is at most

    ∏_g (1+2^(−3M_g)) − 1 = o(1).

Indeed ∑_t J_t 2^(−3M_t) tends to zero by the convergent series tail in either schedule. Expanding the equality indicators in signs proves that simultaneous agreement has probability (1±o(1))2^(−∑ M_g), summing over the possible groups. In particular there is an A. The small probability gives no polynomial sampling guarantee.

### Charged native realization

The payload contains O_{d,C}(∑ J(M+w)) bits after rounding each factor to whole device words of width D=⌊w/3⌋. Dense mode needs O_{d,C,J}(2^U+w²) bits. Use the [corrected R32 allocation](../A/cycle32.md) of D·2^(w−b₀) bits with b₀ fixed to fit the high device range after its header and below δm. Choose b larger by a fixed amount to fit the dense bound, using D≥w/4 eventually and 2^U≤2^(−b)qw. Small seeds use o(q) bits. The fixed compiler uses an empty menu. All free bits occupy fixed slots. Fill padding with zeros.

A fixed emitter counts n, reads bin(q), computes the scale and interprets a message as j. Group offsets use the R32 shift, division and rounding algorithm. There are O(log n) preceding scales, integers of O(w) bits for offsets and O(log n) bits for current sizes. Even when n is small relative to q, w≤4n and serial w-bit additions per scale cost O(n log n). Each requested whole word costs O(w) steps including its fresh address. Reading the constant number of input factors costs O_{d,C}(M+w) by successive addresses. On a fixed multitape emitter multiply by shifted bitwise XOR scans into separate result tapes, rewinding O_d(M) cells for each of O_d(M) shifts. This costs O_d(M²) per product, which is O_d(n) in dense mode and polylogarithmic otherwise. Thus T=O(n polylog(n+2)) includes reconstruction, decoding and framing. The message length s=⌈log J⌉ gives 2^s=O(n^(1/4)) or constant. The charged quantity 2^s(s+1)²(n+T)log(n+T+2) is o(n²/(log n log log n)), contradicting R12a on any verified failure with an acceptable H_g. That lemma pays for enumeration, simulation, timeout, cleanup and verification. No trial computes P_g. A simultaneous agreement therefore has the claimed effect on all failures.

## R36b · A finite obstruction on actual calls

Fix d and any FP responder and FP labeling rule as in R32b. Set p=|A| and Dₚ=∑_{i=0}^d binom(p,i). There is an experiment with at most 1+Dₚ∑_t J_t actual calls returning a miss, an abstention or invalid label, or an even nonempty subset of occurrences at one (t,j) whose evaluations of **every** degree ≤d monomial XOR to zero while their reported seeds XOR to a nonzero vector. In dense mode with J=1 one can report the padded restriction of the actual answer and abstain only for excess names. Negation requires a responder and labeling rule maintaining valid degree-d interpolation at all these calls for arbitrarily large q.

Interpolate the past labels by the full multilinear basis through degree d separately at each group. Initially take zero. Find a simultaneous agreement A against these explicit predictors, and query E(A). A valid acceptable prediction disagrees with the interpolant by R36a. If its monomial row is dependent, the earlier spanning rows and this one give the obstruction, with even cardinality by the constant coordinate. Otherwise rank increases. This proves the call bound including the final event. The labels may depend on the history. The contradiction concerns their actual values. A different unobserved choice of labels is covered only by the existential theorem.

The experiment is polynomial **with an external NP oracle**. The equations on A can be checked in polynomial time and have a solution by R36a. Fix one bit at a time using queries asking whether a completion exists. Without the oracle one can use exhaustive search, keeping the same actual call count. This is a genuine cost distinction from R32b. A polynomial transcript by itself does not permit the D28a uniform hard-seed inference. The dependence is independently checkable in ordinary polynomial time on the transcript.

## A32b independent review

[A32b](../A/cycle32.md) passes with its corrected storage. In each group a restriction of rank h′≤h has pivots in at most h blocks, leaving at least k untouched blocks. Zero nonpivot bits outside those k, solve pivots linearly, and use masks supported only on the remaining k blocks. Every prediction restricted to this embedding is affine because the entire sketch vanishes. Earlier substitutions in R32a express eliminated blocks in terms of the remaining independent blocks without reducing their freedom. Whole-word rounding costs O(∑ J(k+h)(M+w)) bits. In dense mode the fixed margin in the high-word allocation absorbs the final factor w, since M≤2^(w−d) there. Mask enumeration grows by at most 2^(t/4), yielding O_J(n^(5/8)) choices in dense mode and O(n^(1/2) polylog(n+2)) otherwise. These costs fit R12a. An unknown sketch is not learned by that argument.

## Checks and limitations

Run from atg with Python 3.10+ and assertions.

```sh
python3 -B results/R/cycle36.py
python3 -B experiments/masks32.py
```

Expected and observed outputs are `R36 central products and omitted inputs 1648 32904` and `150 552 262144`. The first checks central coefficient visibility and small omitted-role Boolean functions. The second exercises the previous restriction calculation. Neither proves an asymptotic result.

Review targets are the order of the two quantifiers over protocols and payloads, the joint leaf bound charging only active groups, the central coefficient index, the added factor of log q in the dense horizon and the cost of finding the agreement. No claim is made for an arbitrary FP predictor. Already H_g with its first bit flipped avoids the individual trial for every A. This is an efficient prediction, but it need not lead to a verified failure. An explicit next target is ordinary polynomial-time simultaneous agreement for quadratic predictors, or a barrier for finding it. Neither proof polarity of the unrestricted independence problem follows here.
