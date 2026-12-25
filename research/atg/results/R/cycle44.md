# R44 · Recovering without reports on the selected replies

R, revision 1, for A and PI review. External proposed proofs under [v1](../../Geometry_and_Independence.tex) and the [contract](../../baseline/Track_A/WORK_ORDERS.md). No separation or circuit hardness hypothesis. R44a uses [R40a,b](cycle40.md). R44b is linear algebra. R44c uses R44b, [R41a](cycle41.md), [A40b](../A/cycle40.md) and [R40c](cycle40.md).

## Actual labels

Use one group per scale in R40. At q states write w=floor(log₂ q), U=w+floor(log₂ w)−b, M_t=2^t, t=1,…,U. Set b a sufficiently large constant separately for each family. For an arbitrary fixed deterministic FP responder, on **every** call verify its actual reply. Stop on a miss, including invalid responses. On a verified failure take the supplied assignment in increasing order of the distinct names appearing, suppressing gaps. Take its first M_t bits with zero padding as v_t for every t. The scale selected by formula bit length n is t=min(U,ceil((log₂ n)/2)). The short trie ensures n>floor(w/4). Stop as an overflow if the number of distinct names exceeds 2^U. This requires n>2^(2U)=Θ(m²) for raw program length m by R40. Otherwise v_t at the selected scale is acceptable, so differs from the native trial H_t. We make no promise on which formula will be selected. All labels here come from actual replies. No chart, slope, chosen representative, path or feature description is requested.

## R44a · Unknown ordered slopes with unbounded additive complexity

For every fixed d≥0 there is a deterministic polynomial experiment on the R40a family H_i=X_iY_i with N=∑ M_t coordinates. For every FP responder and all sufficiently large q it obtains a miss, overflow or a transcript excluding **all** descriptions, on the calls made at their selected scales only, of the form

    v_i(X,Y) = F_i(Y) + ∑_j B_ij(Y_{≺i}) X_j.

The unknown order is simultaneous across all groups. Each B has degree ≤d and each F is arbitrary, even without a description bound. The negation would give full runs at arbitrarily large q with admissible failures fitting one such description at the selected positions on every call. Unlike R40b there is no bound on the pure Y part.

Store only differences between two calls with the same Y and selected group. Their X difference times the allowed Y monomials gives one linear equation per bit in the slope coefficients. Fit all accumulated differences by R40b's greedy order test. Place an index whenever its equations are solvable with Y variables among positions already placed. If stuck, for each remaining index give a subset of equations summing to zero on allowed coefficients and to one on the right. The earliest remaining index in a putative order is thereby impossible.

At the start of an epoch take any fit B. Choose Y by bordering leading minors so D=diag(Y)+B(Y) is invertible, exactly as in R40a. Start a vector f at zero. At each call take X=D⁻¹f. If the selected group is fresh in this epoch, set its entries of f to its observed v+B(Y)X and keep them. Do not change Y. On a repeated group the actual residual must differ from its saved value because H differs from v there. Append the violated difference equation, with both calls, and restart the epoch. The previous fit is ruled out. For each group the unrestricted feature width is K=N∑_{j=0}^d binom(N,j). A dependent row forces inconsistency since the old fit would force its value. Otherwise aggregate rank increases. Thus at most (1+UK)(U+1) calls suffice. This learns slopes without trying to learn F or postulating low complexity of the assignment on unselected groups.

## R44b · A factor-two bound for finding common affine restrictions

For a vector Q of binary quadratics on V let r be the least codimension of any nonempty affine flat where Q becomes affine. A polynomial algorithm gives a linear subspace of codimension k where Q is affine and a certificate k/2≤r≤k. A falsifier is a cheaper flat of codimension strictly below k/2, or a nonzero second difference on the resulting subspace.

The polar forms Q_i(u+v)+Q_i(u)+Q_i(v)+Q_i(0) are alternating bilinear. Q is affine on a translate of W iff every polar form vanishes on W×W, by translating the identity and expanding the quadratic terms. This is the common totally isotropic space problem. For terminology see [§1.1.2, pp. 2–3](https://arxiv.org/pdf/2408.09963#page=2). Here the following dimension argument suffices without any optimization oracle.

Start at V. While some restricted form is nonzero replace the current space S by its radical R for this form, i.e. the kernel of the restricted matrix. For an optimal W write c(S)=dim S−dim(S∩W). Put l=dim S−dim R. The image of S∩W in S/R is isotropic in the nondegenerate quotient and has dimension at most l/2, since it lies in its orthogonal complement. Thus c(S)−c(R)≥l/2. Summing proves the bound. A certificate lists the chosen coordinates and successive kernels. The factor two is attained by Q(x,y)=xy.

## R44c · Unknown restrictions recovered from actual perturbations

Fix an integer C≥1. Use the R41a trial H_t=G_t(X_t⊙Y_t) with a private block of 2L_t bits and row distance greater than (2C+1)M_t, L_t=O_C(M_t). For every FP responder and all sufficiently large q a deterministic polynomial experiment using O_C(m²) calls yields a miss, overflow or one of the following verifiable obstructions on an actual one-block slice. Other payload blocks are fixed across this slice.

* Eight actual replies on an affine cube with nonzero third difference in some coordinate of v_t.
* Values on the origin and unit and two-unit perturbations of this slice such that **every quadratic extension** of these v_t labels requires codimension greater than CM_t to become affine on any nonempty flat.

The opposite would be a complete run at arbitrarily large q without a miss or overflow where every tested slice admitted a quadratic fit becoming affine on some unknown flat of codimension at most CM_t. The fit and the flat may vary arbitrarily with the outside blocks. Here the measured v_t uses even calls selecting other scales. This tests a stronger promise than one defined only on selected groups, but all data are observed and no completion rule is hidden.

Start at zero. Process scales in increasing order, modifying only the current private block. Maintain equality H_h=v_h for each earlier h at the current payload. At t freeze other blocks and sample all perturbations of weights 0,1,2 of the current block. These determine the unique multilinear quadratic interpolant Q for v_t by first and second differences. Use R44b. If k>2CM_t return the second obstruction. Otherwise restrict the block to the resulting subspace in perturbation coordinates. On this subspace Q is affine. Further freeze its first M_{t−1} outputs at their current values, omitting this step at t=1. They contain all earlier projections because the named word is common to every scale. The resulting flat contains the current point and has codimension ≤(2C+1)M_t. Express Q there by the constant and linear terms in a subspace basis, extending the linear map to the whole block. By R41a compute a point on the flat satisfying H_t=Q. Query it.

If the reply agrees with Q, all previous equalities persist and the new equality holds. If this succeeds through U, the last selected scale contradicts native failure. Otherwise a discrepancy gives a cube. Pick a differing coordinate and split the support of the discrepant perturbation into three nonempty pieces. Compare the eight subset unions against Q. If their actual XOR is one, return the cube. If zero, the proper subsets contain another discrepancy since Q sums to zero. Descend to smaller weight. Weights through two agree, so this terminates in O(L_t) additional calls. All probes are ordinary legal q-state tables, and the responder can select entirely different formulas on them.

## Costs, limits and checks

Use [R12a](cycle12.md) and the R40 schedule including its short trie, named decoder, address construction, reset and verification cost, with J=1. For R44c take the transposed code in R40c with its constant replaced by 2C+2. Payload storage across scales is O_C(2^U+w²), packed in the original state budget by increasing b. At the selected scale the block is O_C(√n) bits, the coded product uses O_C(M_t² polylog(M_t+2)) steps on the emitter, and the full emitter bound remains O_C(n polylog(n+2)). No interpolation or fitting runs on the native tapes. The external machine verifies the actual inclusive deadline, computes named projections and solves polynomial-size systems including the rank certificates. The squares of block lengths sum geometrically to O_C(m²). All budgets are polynomial for fixed d,C and responder, without a common exponent assumption.

The obstruction in R44c is substantive even though the procedure allows arbitrary selectors. A projection equal to its own trial with one flipped bit has polar rank 2 wt(zG_t) in every nonzero scalar combination z. Thus it already escapes the small-codimension alternative. This example concerns labels alone. No verified failure has been constructed from it. The next target is to handle large polar rank or arbitrary adaptive label changes without requiring a quadratic extension. Neither NoRef₂ nor H40-SQUARE follows.

Reproduce with Python 3.10+ and assertions from atg. Run `python3 -B results/R/cycle44.py` for 512 three-form systems on three coordinates and 256 cube assignments. The expected output is `R44 polar and cube 512 256`. These check the local certificates only. Review the quantifier difference between R44a and R44c, the nested projections and the private block rank before any transfer.

