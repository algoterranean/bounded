# Z537 — exact squarefree feature composition and checked AND clauses

**Status: finite Boolean support algebra and actual AND-clause
semantics checked in Lean.** This supplies the monomial composition
ingredient of PI210, not the native forced-tag source construction,
clock/width feasibility, or an arbitrary original-D trace theorem.

In `proofs/MonomialComposition.lean`, a squarefree support is a
distinct finite list of base coordinates; its genuine monomial value
on the base bit assignment (v) is the Boolean conjunction of those
coordinates. A factor product is the conjunction of the monomial
values of its ordered factor support lists.

- `unionNormalize` is an explicit duplicate-removing support list
  constructor. Its exact membership, distinctness and nonincreasing
  cardinality are proved. `product_flatten` and
  `monomial_normalize` prove genuine Boolean evaluation:
  [
  \prod_{i} m_{S_i}(v)=m_{\bigcup_i S_i}(v).
  ]
  The equality is valid even for overlapping supports, repeated
  variables in factor input lists, and empty factors/products, since
  Boolean conjunction is idempotent. No formal high-degree
  polynomial identity is assumed.
- `union_degree_bound` proves a product of at most (b) factors
  each supported on at most (d) coordinates has squarefree support
  size at most (bd).
- Conversely, `chunk_support` constructs an actual partition of
  every distinct support (S) with (|S|\le bd), by taking/dropping
  up to (d) consecutive names at each of at most (b) steps. The
  flattening is proved to be exactly (S), each chunk is distinct
  and size at most (d), and no assumption of a favorable factor
  family or an arbitrary subset decomposition is needed.
  `monomial_cover` consequently proves that every such monomial
  is a product of at most (b) degree-(d) squarefree monomials,
  uniformly in every base valuation.
- `chunk_support_sublist` strengthens this to actual sublists of
  the original support. Therefore if the input subset is in a
  specified canonical coordinate order, every chosen factor has
  that same canonical order; the feature set need not provide all
  permutations of a support. `checked_gate_composition` applies
  this to a finite advertised feature list containing every
  canonical distinct support of size at most (d).

For the actual feature truth constraints, the file implements the
ordinary Boolean CNF gate
[
\bigwedge_i(\neg y\lor x_i)
\quad\land\quad
(y\lor\neg x_1\lor\cdots\lor\neg x_j).
]
The check `andGateOK` evaluates these clauses directly, using actual
Boolean values. `andGate_exact` proves both directions of
equivalence to (y=\bigwedge_i x_i), including the zero-input unit
case (y=1). `gate_feature_agreement` proves that all passing
gate-clause checks yield exactly the claimed feature bits; conversely
the intended AND values pass those checks.
`checked_gate_composition` then derives that a product of at most
(b) actual advertised output coordinates equals each degree-at-most
(bd) base tag monomial, provided all canonical degree-(d)
features are present and the actual gate clauses pass.

This is the exact finite feature projection required before using
Z529's low-degree erasure stability on actual forced successful tag
outputs. Additional linear-span/rank duality and native clauses
must still be charged and checked. In particular fresh variable names,
literal order, complete native CNF encoding, true maximum-name
assignment size, actual positive source witnesses, real canonical
padding/time guards, all genuine old success/miss traces and the
actual verification relation are not mechanized here. There is no
arbitrary-D source rank or trace-totality claim.

Checked Lean 4.26.0 / Std, standalone:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/MonomialComposition.lean`.
Exit 0. `product_union`, `monomial_cover`,
`explicit_feature_composition`, `andGate_exact`,
`gate_feature_agreement` and `checked_gate_composition` all
report `[propext, Quot.sound]`. No sorry/custom axioms.
Unused section-variable linter warnings only.
