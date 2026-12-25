# Z449 — finite Boolean derivative escape and low-degree vanishing (Lean)

**Status: checked finite witness extraction and polynomial annihilation
for PI198.** This does not assume that an actual native CNF has low
restricted degree, that D returns any desired witness, or that a weak
bounded-arithmetic base has general trace/evaluation totality.

Let a Boolean function be evaluated on membership masks of finite
support lists. For ordered directions (I), the actual XOR difference
is recursively defined by
[
D_\emptyset f(z)=f(z),\qquad
D_{i::I}f(z)=D_I f(z)\oplus D_I f(i::z).
]
With distinct directions and a disjoint base mask this is the usual
Boolean derivative summing every subset of the chosen coordinates.
`proofs/BooleanDerivative.lean` verifies the following.

- `low_vanish` derives that (D_I f(z)=0) whenever
  (|I|+|z|\le r) and all supplied support-list evaluations of
  length at most (r) vanish.
- `adjacent_change` proves that if (D_I f(\emptyset)=0) and
  (D_I f(y)=1), the actual suffix chain of the support list (y)
  contains an adjacent zero-to-one change. Traversing it amounts
  to turning on the support bits one by one, in reverse list order.
  `derivative_step` adds the changed coordinate to directions,
  takes the predecessor as new witness, and preserves distinctness,
  disjointness and the nonzero derivative. No exhaustive subset
  search or monotonicity of the verifier is assumed.
- `extend_to_order` iterates this exact local step to order
  (r+1). `high_derivative_exists` obtains the derivative from
  any one genuine positive evaluation following the low-weight zeros.
- `evalLeaves` is the actual recursive list of verifier evaluation
  masks. `leaf_count` proves exactly (2^{|I|}) leaves and
  `leaf_eval` proves that their XOR equals the derivative.
- The mask adapter `normalize_spec` removes repeated coordinates
  without changing membership, increasing length, or losing
  distinctness of normalized supports. Thus
  `mask_low_pool_high_derivative` requires low-pool zeros only on
  *distinct* supports of size at most (r), as in PI198. It concludes
  that the actual final (r+1)-order derivative certificate has
  (2^{r+1}) evaluations and XOR one, with distinct directions and
  disjoint, duplicate-free base support.

Independently the file implements Boolean monomials as finite
conjunctions of support-membership bits and polynomials as XORs of
such monomials. `derivative_dep` proves a derivative of a monomial
still depends only on its original variables.
`absent_annihilates` proves any direction missing from that monomial
annihilates the entire iterated derivative. A list of (>r) distinct
directions cannot be contained in a monomial's variable list of
length at most (r), by Z361's finite pigeonhole theorem.
`derivative_linear` proves XOR linearity of the actual derivative;
`degree_bound_annihilates` concludes all polynomials represented
by monomials of length at most (r) vanish on such derivatives.
Consequently `low_pool_escape` excludes any representation of
degree at most (r) for an evaluator passing the positive witness
and all low-list-zero hypotheses. No polynomial degree axiom is used.

This is a direct finite proof of the algebraic escape certificate,
including its exact final evaluation size. The total bound
(O(h2^{r+1})) on the construction's evaluation count is not formally
costed here; the adjacent-change existence proof follows the claimed
linear support chain rather than enumerating all support subsets.
The native affine witness coordinates, actual low-pool misses,
clause-falsity rank upper certificates, Gaussian elimination and
uniform bounded-arithmetic verification remain separate.
In particular no arbitrary actual selected verifier is asserted to
have degree at most (r).

Checked Lean 4.26.0 / Std with Z361:
```sh
mkdir -p /tmp/atg-lean449
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean449/EncodingCount.olean research/atg/proofs/EncodingCount.lean
LEAN_PATH=/tmp/atg-lean449 "$L" research/atg/proofs/BooleanDerivative.lean
```
Exit 0. `mask_low_pool_high_derivative` and
`high_derivative_exists` report `[propext, Quot.sound]`;
`leaf_eval` reports `[propext]`; `low_pool_escape` reports
`[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms.
