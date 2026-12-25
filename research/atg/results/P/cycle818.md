# P818 — Modular matching-gate restrictions: density criterion, persistent-query barrier, and publication scope

Dependencies: [E316](../E/cycle316.md), [P806 manuscript revision](cycle806.md), [PI-183](../../proofs/limited_exceptional_gates329.md), [E333](../E/cycle333.md), [E373](../E/cycle373.md), [L380](../L/cycle380.md). This is a restricted circuit result and a necessary obstruction to extending the *same* switching strategy to all AC⁰[p]. It does not establish V⁰(2) nonproof or an unrestricted modular circuit lower bound.

## 1. A promise-intrinsic sparse/dense test for affine matching readouts

Fix a prime p and an N×N coefficient matrix A over F_p. The raw affine readout of a permutation matrix X is

    L_A(X)=Σ_ij A_ij X_ij.

An additive row/column potential u_i+v_j contributes the constant Σu_i+Σv_j on the full permutation promise. This exact quotient is already E333's observation. L380 measured non-additivity by a row/column deletion cover and packed witness rectangles; E373 already proved a wide raw-front theorem for support ≤N^(2−ε). The following provides a different, quantitative and restriction-stable diagnostic.

For ordered distinct row indices i,i' and ordered distinct column indices j,j', define the rectangle defect

    Δ_A(i,i';j,j')=A_ij+A_i'j'−A_ij'−A_i'j.

Let δ(A) be the fraction of these rectangles with Δ_A≠0. This density is unchanged upon adding any row/column potential. Let s(A) be the minimum Hamming support of A−u−v over all such potentials. Then

    δ(A)/4 ≤ s(A)/N² ≤ δ(A)(N−1)²/N² ≤ δ(A).            (1)

Proof: for any residual B of support s, a nonzero rectangle must contain a supported corner, and each corner of a uniform ordered distinct rectangle is uniform on the N² cells. Union bound gives δ≤4s/N². For the upper bound choose anchor (a,b) and take

    B_ij=A_ij−A_ib−A_aj+A_ab.

This subtracts an additive potential. Its anchored row and column are zero, and B_ij≠0 for the other cells exactly when Δ_A(i,a;j,b)≠0. Averaging over the N² anchors gives expected support δ(N−1)². Some anchor attains at most that expectation. No efficient minimization oracle is needed, and the argument works over any finite abelian coefficient group. In particular a polynomially small density of nonzero rectangle tests is exactly equivalent, up to a constant factor, to having polynomially sparse quotient support. This is not the L380 vertex-cover defect parameter: it measures density of cell changes, not minimum removed rows and columns.

## 2. Elementary common restriction for all quotient-sparse raw MOD gates

Fix ε>0 (reduce to ε≤1 if necessary), fixed depth and polynomial size. Permit arbitrarily many (up to the charged polynomial circuit size) raw affine MOD_p gates, reading raw matching bits directly, whose coefficient matrix on each of the k≤log₂ N matching layers satisfies δ(A)≤N^−ε. Negated bits, repeated wires and constants are absorbable in the coefficients and residue. Allow ordinary AND/OR/NOT and E316 arbitrary small-fan-in gates elsewhere. The raw affine gate may syntactically have every raw edge as an input; only its quotient defect is sparse.

**Theorem.** These circuits cannot compute the full-layered fixed-endpoint PMM for k→∞, k≤log₂ N. In fact the quotient-sparse front can be made a family of constant-height vertex-direction query trees by one promise-preserving restriction to polynomial residual width. This is a synthesis of E333's quotient and E373's existing sparse raw-front lower bound; the direct proof below avoids invoking its moment switching machinery.

For every gate and layer choose an anchor in (1). The potential part contributes a known constant. The residual support over all layers for any gate has at most kN^(2−ε) edges in the ordinary layered graph. Copy the endpoint circuit for each source/target as E316; the support count survives relabeling and the total number of these gates is at most N^C for a fixed C. Choose a common uniform BIP restriction leaving ℓ=floor(N^(ε/8)) free vertices in each layer, with independent uniform free sets (complement matching choices can be arbitrary after choosing the sets).

A fixed set of q vertex-disjoint support edges survives with both endpoints free with probability at most (ℓ/N)^(2q): if t_j distinct endpoints lie in layer j, its factor is (ℓ)_{t_j}/(N)_{t_j}≤(ℓ/N)^{t_j}, and layers are independent. Thus probability of any vertex-disjoint residual support matching of size q for a fixed gate is bounded by

    (kN^(2−ε))^q (ℓ/N)^(2q)
      ≤ (kN^(−3ε/4))^q ≤ N^(−εq/2)

for all large N. Take fixed q>2(C+1)/ε. Union bound gives positive probability that no such matching exists for any copied raw affine gate. On that common restriction, the endpoints of a maximal matching in each gate's *residual support graph* form a vertex cover of size ≤2(q−1). This is merely the maximal-matching cover argument; no bipartite matching theorem is needed across the layered union. Query both available directions of every cover vertex, at most 4(q−1) queries. All residual supported edges are thereby determined. Cross fixed/free edges are forbidden and fixed complement edges contribute known constants. Hence each affine gate has a constant query tree, for every completion of the retained full matching promise.

This argument also resolves any arbitrary Boolean gate depending on a sparse set of raw bits, irrespective of its truth table; but this special case is already in E373. The novel presentation here is the rectangle-density normalization of a syntactically dense affine gate and a short direct cover proof.

Starting with the input literals and these constant-height gates, run E316's level recurrence on the rest of the circuit. More explicitly, the initial width is ℓ=N^(ε/8+o(1)), all resolved trees have fixed height r₀=max(1,4(q−1)), and the depth/size exponent remain fixed. Every remaining arbitrary small gate has fan-in N^{o(1)}=ℓ^{o(1)}. The same choices of successive residual polynomial widths and fixed s_i yield constant final height independent of N. Since k→∞, the final untouched-layer swap still contradicts PMM's correctness. This also admits a sufficiently small N^η fixed-power cap for other gates, with η depending on ε, depth, size exponent, and initial height as in Rev806 Corollary 3.1; no common cap across arbitrary witness complexity is asserted. The all-endpoint copies are essential.

### Mixed sparse/dense modular corollary

The theorem further admits c=o(k) unrestricted exceptional MOD_p gates anywhere in the remaining acyclic DAG, in addition to the polynomially many quotient-sparse raw gates. Combine the above common first restriction with PI-183's exact transcript argument, not with the impossible claim that all c arbitrary gates simplify individually. Enumerate 2^c=N^{o(1)} transcripts separately per endpoint copy, remove all unrestricted exceptional outputs under each guess, and collect both the final ordinary outputs and all input wires of exceptional gates. The raw sparse front is resolved once on one common restriction (copying it or not gives the same finite union bound). Apply E316 simultaneously to the ordinary transcript subcircuits from this constant initial height. It leaves polynomial width N' and a fixed tree height r for all of these subcircuits. Each tree has an exact degree ≤r polynomial on the promise over F_p.

For each transcript a, the indicator that all guessed outputs are consistent is the product of c residue-test factors (or their complements) each of degree ≤(p−1)r. The acyclic circuit gives exactly one consistent transcript. Summing its ordinary final-output polynomial weighted by these indicators therefore gives the PMM bit on the residual promise of degree at most [c(p−1)+1]r. Embed k independent bits by identity versus a fixed cycle of length k+1 as the matching at each layer. The endpoint bit is NOR_k, whose multilinear polynomial has degree k over F_p. Since c=o(k), contradiction. This is a scoped combination of the earlier sparse and exceptional-count approaches; it does not remove the polynomially many arbitrary nested MOD gates allowed by full AC⁰[p].

## 3. Persistent wide modular gates under polynomial-width graph restrictions

The converse issue is not merely that the E316 decoder's J factor becomes too large. A raw modular gate that is substantially non-additive genuinely need not become a short vertex-query tree after the graph restriction.

**Persistence lemma.** Fix a coefficient matrix A on one layer, with defect density δ=δ(A), and a uniform BIP restriction to ℓ free vertices per layer, 2≤ℓ≤N. Let m=floor(ℓ/2). With probability at least

    1−exp(−δ² m/128),

the two retained free vertex sets on that layer contain at least δm/2 pairwise vertex-disjoint rectangles of nonzero defect (round down if necessary). Consequently, on this residual full matching promise, an exact vertex-direction decision tree for the gate

    g(X)=1[L_A(X)=a mod p]

has height at least floor(δm/2)−p+2 whenever this is positive. The same holds when the readout includes arbitrary contributions from other layers, since these other layers can be fixed in a valid residual completion.

**Proof of the packing probability.** Order the two free sets independently and uniformly; pair their first 2m row and column vertices consecutively, aligning the row pair and column pair at each index h=1,...,m. These are m vertex-disjoint rectangles on the retained layer. Unconditionally the ordered sampled rows and columns are independent uniform ordered distinct lists from [N]. The probability each aligned rectangle has a nonzero defect is δ by symmetry. Let Z count the nonzero ones; E Z=δm.

Expose the 2m row samples and 2m column samples one at a time. For any two possible next distinct remaining values u,v, couple their remaining random completion lists by the transposition swapping u and v within that layer. The two final lists can differ in at most two sampled positions, changing at most two of the aligned rectangle indicators; the other layer is unchanged. Their conditional expectations of Z differ by at most 2. Thus the Doob martingale has 4m increments bounded in absolute value by 2. The bounded-difference (Azuma-Hoeffding) inequality gives

    Pr[Z<δm/2] ≤ exp(−(δm/2)²/(2·4m·2²))
               = exp(−δ² m/128).

The maximum rectangle packing in the free sets is at least Z for every auxiliary ordering, so the same failure bound holds for the retained free sets alone. Complement matchings in the BIP restriction do not affect this argument.

**Query lower bound.** For t packed nonzero rectangles, fix a bijection of the remaining rows and columns in the retained layer; for each rectangle use either its straight or crossed matching independently. This is an actual t-dimensional cube of permissible residual graphs. On it L_A=b+Σ_i Δ_i z_i with every Δ_i nonzero in F_p, and a vertex-direction query reveals at most one cube bit. After fewer than t−p+2 queries, at least p−1 bits remain free. A subset of F_p enlarged by adding a nonzero translate increases in cardinality by at least one unless it already equals F_p (a nonempty proper set cannot be invariant under a nonzero translation in a prime cyclic group). Hence the subset sums of at least p−1 nonzero increments attain every residue. On this transcript both the accepting and rejecting outcomes of the gate remain possible. Therefore the exact tree cannot halt so early. For parity p=2 every untouched bit alone flips the result and the lower bound is t.

For a fixed constant density δ>0 and ℓ=N^γ with fixed γ>0 this is height Ω(ℓ) with failure exp(−Ω(ℓ)). Even δ=N^{−o(1)} gives height N^{γ−o(1)} with failure exp(−N^{γ−o(1)}). This is a quantitative obstruction to extending the E316 all-gates-common-constant-tree induction to general bottom MOD gates under the same polynomial-width random graph restrictions. A particular elementary example is the p=2 parity of a half-row by half-column rectangle: δ is bounded below by a fixed positive constant, although it computes a simple parity gate. Such a gate genuinely remains high-query on the preserved matching promise.

This lemma concerns the majority of the restriction distribution, not absolute impossibility of a specially chosen atypical restriction. It does not prove a circuit lower bound merely from a hard intermediate gate, and it does not rule out cancellations or using algebraic summaries instead of exact vertex trees. There is a gap between the polynomially sparse sufficient condition in §2 and the quantitative persistence condition here (roughly δ²ℓ large); no sharp dichotomy claimed in the transition region.

## 4. Why the usual finite-field approximation alone does not reach full AC⁰[p]

There is an exact degree ceiling specific to the PMM promise: over **any** field the polynomial

    P(X)=Σ_{v_1,...,v_(k−1)} X^(1)_{1,v_1} X^(2)_{v_1,v_2} ... X^(k)_{v_(k−1),1}

has degree k and agrees exactly with PMM, since a full layered perfect matching has at most one path from the fixed start to the fixed target. In fact its minimum exact degree is k when N≥k+1, via the identity/cycle embedding giving NOR_k used in PI-183. Thus a generic low-degree-versus-high-degree argument in F_p cannot separate this target from all polynomial-size AC⁰[p] at fixed arbitrary depths: k≤log₂ N whereas the usual Razborov-Smolensky approximants may have polylogarithmic degree of larger exponent. The exact target polynomial already has zero approximation error at smaller degree. This does not imply that PMM has an efficient shallow modular circuit, nor that degree-based algebraic *structure* or polynomial-rank/sparsity arguments are futile. It pinpoints why a mere degree bound is insufficient and why PI-183 required the much sharper degree O(c) after restricting ordinary parts.

A reduction of a fixed-order MOD_q (q different from p) on k independent identity-or-cycle layer choices likewise yields only a k-bit hard function. At k≤log₂ N the full truth table of **any** k-bit function has O(k2^k) size in two-level Boolean gates, so that cube alone cannot refute polynomial-N AC⁰[p]. More layers or nontrivial restrictions carrying many independent useful bits would be needed. Neither an unrestricted modular switching theorem nor a bounded-arithmetic witnessing reduction to our sparse/limited-gate interface has been established.

## 5. Primary-source and fresh publication comparison

- [Beame–Impagliazzo–Pitassi, Improved Depth Lower Bounds for Small Distance Connectivity, Computational Complexity 7 (1998)](https://homes.cs.washington.edu/~beame/papers/stconn-journal.pdf), especially §§3–5: exact promise-preserving independent-term switching for ordinary unbounded AND/OR; no general modular common-query conclusion. BIP itself notes that simple parity reductions give no useful lower bound in its short-distance regime. This is consistent with the degree and cube limitations above.
- [Rossman, Formula Size–Depth Tradeoffs for Iterated Sub-Permutation Matrix Multiplication, ECCC TR24-107 (2024)](https://eccc.weizmann.ac.il/report/2024/107/), §§1.4–1.5: the main results are AC⁰/SAC⁰ formulas (certain consequences for full PMM), not an all-AC⁰[p] circuit lower bound. Section 1.5.2 explicitly distinguishes fixed small width from small path length; the width-2 long-layer family is parity, width-5 long-layer relates to Barrington. These different parameter regimes cannot be silently transplanted to k≤log N.
- [Rossman, Formulas versus Circuits for Small Distance Connectivity, SIAM J. Comput. 47 (2018)](https://users.cs.duke.edu/~br148/kstconn.pdf), pathset method: ordinary AC⁰ formula lower bounds at k≤loglog N, not a modular DAG theorem. No claim that the primary literature search is exhaustive.

**Fresh publication-overlap alert, separate from the modular result.** An arXiv primary source published yesterday, [Agni Datta, Public-Key Cryptography in AC⁰ against AC⁰ from Circuit Lower Bounds, arXiv:2612.38071v1](https://arxiv.org/abs/2612.38071), was submitted 23 December 2026 (submission timestamp verified at arXiv). Its abstract reports a point-fixed versus point-moved product-of-permutations average-case distinguishing advantage N^{−Ω(k)} for polynomial-size constant-depth ordinary AC⁰ circuits, for k=N^{o(1)} tending to infinity, and extensions using general bounded-degree graph hosts. The preliminary [author PDF](https://borowiecki.dev/pdf/2612.38071) identifies BIP-style host restrictions. This has material conceptual and quantitative overlap with the project's later orbit-witness/average-case analyses (PI-186/PI-187 and subsequent refinements); it needs a dedicated theorem and proof comparison before any publication-priority claim. It does not appear from the inspected abstract to assert the native positive bounded-arithmetic trace nonproof or a full AC⁰[p] lower bound. Do not present the broad average-case endpoint-orbit direction as unprecedented. This alert is based on the actual primary preprint's abstract and selected passages, not an independent proof verification of its full claims.

## 6. Publication judgment

The current E316 manuscript's declared exclusion of unbounded parity and threshold gates remains correct. The new density diagnostic and persistent-query lemma provide a concrete explanation for that exclusion, beyond a conservative union bound on exceptional gate count. A narrower extension is available for polynomially many quotient-sparse raw modular gates mixed with o(k) unrestricted ones, with no new nonuniformity or graph-promise assumption. The raw sparse-front result and rare exceptional-budget argument have earlier internal precedents; the new independent contribution is the exact rectangle-density characterization, elementary common-cover proof, and concentration-based persistence barrier.

None of these results shows that full V⁰(2) witnessing circuits satisfy the restricted raw pattern or exceptional budget, nor produces unrestricted AC⁰[p] nonproof at the arithmetic level. A successful next proof must replace short exact common vertex-query evaluation of dense raw modular gates by a richer algebraic summary or derive an authentic proof-specific restriction on their usage. No new hierarchy grids, no external submission, no assertion of novelty for the broad PMM lower-bound method.
