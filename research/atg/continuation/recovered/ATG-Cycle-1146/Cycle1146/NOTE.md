# ATG cycle 1146 — linear-measurement oracle barrier for fixed-clock refuters

## Scope and motivation

C1145 identifies a certified tensor-architecture obstruction in the P=NP branch, but nothing in arbitrary computation trace locality guarantees its bounded-alternation structure. In particular local bitwise transitions can still compute equality across two separately grouped inputs, whose communication matrix has exponential rank. Rather than add another restricted-architecture result, this cycle returns to the P!=NP branch and asks whether the previously established fixed-clock/refuter relativization barrier (C1137) persists when an algorithm is given access to algebraic extensions, not just point queries. The answer is yes for an explicit class of linear-measurement algebraic oracles. This clarifies what sort of ATG method cannot, by itself, remove the remaining hypothesis.

## 1. Linear-oracle model

Let K=2^n and let T_n map {0,1}^n to {0,1}^{3n}, chosen by independently uniform table entries. Write a table as K rows of 3n bits over F2. A stronger hypothetical oracle grants any linear measurement a in F2^K and returns the vector a^T T_n. We count scalar-row measurements, allowing a to be chosen adaptively and even giving its arbitrary description for free for the lower bound. Ordinary lookup is the special case a=e_x. All other table slices are independently sampled.

This model subsumes polynomial-bit-cost access to the standard multilinear extension of each output bit in fields F_{2^k}: a query evaluates a linear combination of table entries with weights

    a_x(z) = product_i (z_i if x_i=1 else 1-z_i).

Decompose the field-valued coefficients in a fixed F2 basis; one query can be simulated by at most k binary linear measurements of the full output vector. The polynomial-time query algorithm can only describe field elements/query strings with polynomially many bits. The bit-coordinate oracle can also be encoded on combined input (x,index); its multilinear extension across an index of output coordinates is simulated by taking the vector of coordinate-extension evaluations at z_x and linearly combining with the index weights. Unused indices are zero. Choose distinct input lengths for the respective n-slices, and default all other slices to zero. This is a specific characteristic-two coordinatewise extension setting, not an assertion for arbitrary integer precision or additional nonlinear graph-relation oracles.

## 2. Adaptive hidden-coordinate lemma

Let H be the span of previously exposed measurement rows, of dimension d<K, and condition on the exact transcript of their answers. All 3n output columns are independent, uniform on the corresponding affine fibers. Adaptively chosen past queries do not alter this fact when the exact transcript is fixed: a deterministic query path is determined by earlier answers. Any previous random hidden coordinate selections are also fixed, with their coordinate answers included among the exposed measurements.

Define S = {x : e_x notin H}; its size is at least K-d since distinct unit vectors are independent. Choose x uniformly from S independently of the remaining table, and give a new algorithm y=T_n(x), but not x. Because e_x is independent of H, y is uniform on {0,1}^{3n}, independent of x. Let the algorithm make at most Q additional binary linear-row measurements and guess x.

**Lemma.** Its conditional probability of guessing x is at most

    (d+Q+1)/(K-d).                                      (1)

This includes arbitrary adaptive measurements and arbitrary already-fixed other slices.

Proof. Consider a null experiment with the same conditional table distribution but y uniform independently of it, and hidden x uniformly from S. For fixed x,y compare the actual experiment, where T_n(x)=y, with the null experiment. Before e_x enters the available row span, every incoming measurement either lies in the prior span (its answer is fixed), or is independent of that span together with e_x (its full answer vector is fresh uniform in both experiments). If e_x enters the span upon the next row, stop **before** revealing that row's answer. Consequently the two distributions of stopped transcripts (including the choice of the triggering row, or the terminal guess if there is no hit) are identical. This is an adaptive deferred-linear-decisions coupling. The affine independence statement follows from elementary linear algebra: if a row is not in the span of the constraints, a kernel vector toggles its bit without changing the others, so its value is equally likely to be 0 or 1; independent output columns make the vector uniform.

In the null experiment x is independent of the *full* algorithm transcript and its guess. For each fixed full null transcript the final span has dimension at most d+Q, so contains at most d+Q distinct unit vectors. Hence among the at-least-K-d possible hidden x, at most d+Q are hit by the span, and at most one further x equals the terminal guess. The event "hit or guess correctly before a hit" is determined by the stopped transcript; therefore its probability in the actual experiment is the same as in the null experiment. It includes actual success. This proves (1).

The dependence on the total dimension d+Q is deliberate: Q additional rows can expose more than Q previously unavailable coordinates because the old span may contain differences. E.g. e0+e1 and e1+e2 expose none of the three unit vectors until e0 is added, at which point all three enter. Counting only newly queried rows would be wrong.

## 3. Repeated inversion tests, uniformly over descriptions

Fix a deterministic code that on all inversion challenges at this slice makes at most Q linear measurements. Repeatedly choose a hidden x outside the span of exposures so far, supply y=T_n(x), run the algorithm, and reveal x and its true coordinate value afterwards. One test adds at most Q+1 rows. Exact transcripts (including revealed x and y and the algorithm's guess) determine whether it succeeded, so conditioning on prior successful tests as well does not impose any further non-affine table constraint after the exact transcript is fixed.

Take r=floor(K/[8(Q+1)]). Before each of the r tests d<=K/8. For Q+1<=K/8, (1) gives conditional success at most 1/2. Thus

    Pr[algorithm returns the original x for every x] <= 2^(-r).          (2)

Indeed correctness on every x implies success for any randomized selection of the test inputs. This remains true conditional on every other table slice, which is independent of this one. It does not assume independence of overlapping adaptive tests.

With probability at least 1-K(K-1)/(2*2^(3n)), T_n is injective. The collision probabilities are summable over n. Thus with probability one all sufficiently large slices are injective (Borel–Cantelli); in such slices a successful inversion of y must output the original x.

Fix any standard clock degree s. Relativize the SAT search syntax to explicit oracle circuits, including point-query circuits F_y asserting T_n(x)=y. These challenges have polynomial description length in n, even with the 3n output-coordinate checks. A bit-cost deterministic native oracle machine running for at most (|F_y|+2)^s steps can execute only Q(n)=poly_s(n) binary linear measurements after simulating its bounded-size characteristic-two extension queries. The query strings and field elements must be physically represented on the query tape. In the finite probability calculation a fixed code and all other slices are held fixed; an auxiliary output-vector oracle only strengthens its access.

For all code descriptions of length <=M choose n=ceil(2 log2(M+2)), so K>= (M+2)^2 and K<2(M+2)^2. For sufficiently large M, Q(n)+1<=K/8, and r>=3M+2. There are fewer than 2^(M+1) codes. The union bound in (2) shows that the probability any such code correctly inverts all x at this slice is at most 2^(M+1-r)<=2^(-2M-1). This is summable over M. Intersect probability-one events for all standard degrees s and with eventual injectivity over n. No independence of the events over M is required.

## 4. Consequence for the fixed-clock independence route

Fix a realized oracle A and its coordinatewise multilinear extension B (including access to ordinary A) satisfying the above property. For each standard degree s there is a fixed finite threshold M_s, chosen also past the injectivity threshold. On input code e use M=max(|e|,M_s), n as above, enumerate all x in the K-point slice, obtain y=T_n(x), and run e on the oracle circuit F_y at the exact fixed clock. Check the proposed witness. The enumeration has <=2(M+2)^2 trials; generation, evaluation and clocked simulation are polynomial relative to B for each fixed s. At least one valid witnessed failure is found. Invalid codes can be treated separately. Therefore for every s a total deterministic FP^B witnessed refuter R_s exists.

This oracle has NP^A not subset P^B: if every NP^A language had a B-polynomial algorithm, the standard prefix-extension predicates for the inversion relation would yield a B-polynomial search algorithm, contradicting the eventual inversion failure for its clock degree. In particular P^B != NP^B.

In the true universal B-PV theory U^B, the open universally closed assertion that R_s produces a correct witnessed failure for every valid code is true and is an axiom (with the symbol for R_s). This proves the relativized fixed-clock lower bound L_s^B for every standard s. Thus

    P^B != NP^B   and   U^B |- L_s^B for every standard s.

The C1130/C1135 route seeking some U^B nonproof of a fixed-degree bound from P^B!=NP^B alone **cannot be established by an argument valid in this algebraic-oracle model**. Its obstruction survives access to characteristic-two multilinear coordinate extensions, and even the stronger linear measurements used for the bound. The field/tensor geometry limitation is specific and stronger than the ordinary point-query barrier of C1137.

Limitations:
- This is a barrier to that *specific true-universal fixed-clock no-refuter premise*, not a counterexample to independence of D over ordinary PV1, nor even proof of a relativized conventional D or not-D in U^B. A model could satisfy every fixed s lower bound while a nonstandard code/degree witnesses D.
- The relativized problem is oracle-circuit SAT, not ordinary CNF; the true universal theory is not bare textbook PV1. Refuters have oracle- and s-dependent constants; no uniform bound across variable nonstandard s is shown.
- We have not shown a general Aaronson–Wigderson algebrization theorem for bounded-arithmetic independence. The construction handles coordinatewise characteristic-two finite extensions, not arbitrary nonlinear evaluations such as the separate extension of the graph relation T_n(x)=y, which could allow recovering hidden x directly.
- Random-oracle and algebraic-query lower bounds are established themes. The narrower contribution is the adaptive multi-test inversion estimate and its exact code-length-small, deterministic refuter consequence for this proof route. Novelty against the full literature is not established.

## 5. Verification and references

Lean 4.26.0 checked seven supporting F2 dot-product/kernel-shift pairing and arithmetic rank-budget lemmas without sorryAx (LinearOracle.lean, lean.log). Python exhaustively checked four-coordinate, two-output-bit tables for 621 prior-transcript spaces, 8,080 exact stopped-transcript distribution comparisons, 176,128 finite table evaluations, and a rank-burst regression. These are checks of the finite mechanisms, not Lean formalization of the full probabilistic oracle construction or any unrelativized independence theorem.

Prior work:
- C1137, ordinary random-permutation witnessed refuter barrier (archive libfile_fde3_f-e5ff1ec8ca9081918a31308be52ccb09_fb7a88bcf94c8191a27fb1d0b14773c6).
- Aaronson and Wigderson, Algebrization: A New Barrier in Complexity Theory (2009), https://www.scottaaronson.com/papers/alg.pdf (algebraic query access and oracle separations; do not conflate with our metamathematical fixed-clock property).
- Pich and Santhanam, Towards P != NP from Extended Frege Lower Bounds, https://eccc.weizmann.ac.il/report/2023/199/ (refutation-witness approach).
The key next problem is to identify a non-black-box, non-coordinatewise-algebrizing property of ordinary CNF syntax, or a different model construction that does not require U nonproof of a fixed clock. Continue the research; do not simply generalize the oracle class again.
