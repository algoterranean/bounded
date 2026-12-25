# Z425 — concrete GF(2) affine one-hot obstruction and tuple-cover cardinality

**Status: finite algebra and cardinality Lean-checked.** This verifies two
actual geometric ingredients of G415, not the existence/size of its chart
certificates for fixed-D histories, nor any bounded-arithmetic independence.

For (m) Boolean coordinates, use vectors (operatorname{Fin}(m)	o
mathrm{Bool}) and unit vector (e_i(j)=[j=i]). The affine chart is defined
by its explicit offset and GF(2) basis matrix:
[
A(x)=ooplusigoplus_i (x_iwedge B_i).
]
`proofs/AffineOneHot.lean` proves its algebra from the matrix definition,
rather than assuming its affine closure.

- `xorSum_add`, `and_distributes), and `linear_add` prove the
  needed Boolean distributivity and linearity on explicit GF(2) vectors.
  `affine_triple` proves odd-XOR closure
  (A(xoplus yoplus z)=A(x)oplus A(y)oplus A(z)).
- `three_units_not_onehot` proves that the XOR of three distinct
  unit vectors cannot be a unit vector, by evaluating two of the
  corresponding coordinates and deriving contradictory equality of
  labels. Consequently `affine_three_labels_impossible` rules out
  three distinct labels whose explicit coefficient witnesses give unit
  outputs in a wholly legal affine chart.
- `affine_label_bound` proves that every duplicate-free list of
  labels from a legal affine image has length at most two. The proof
  applies to any dimension of the coefficient space, not just
  enumerated small charts. `affine_projection` and
  `projected_label_bound` verify that restriction to a field
  preserves the concrete affine matrix image, so the same result
  applies to each one-hot coordinate block of a joint chart.
  The finite-cardinality statement, not a separately formalized
  vector-space rank/dimension theorem, is the asserted result.

The second component builds an actual Cartesian tuple enumerator for
the finite per-field label lists, proves its length equals the product
of their lengths, and proves that each tuple consisting of legal
per-field labels occurs. Applying Z361's finite subset counting theorem
to distinct observed tuples derives:

[
Jle 2^dquad	ext{(one chart with (d) one-hot fields)},qquad
Jle K,2^dquad	ext{((K) such charts covering the observed tuples)}.
]

`chart_cover_bound` permits overlapping charts: each of the (J)
actual distinct label tuples must occur in the chart cover, while the
total number of enumerated candidate tuples across charts is bounded by
(K,2^d). This verifies G415's tuple-cardinality lower
bound (Kgelceil J/2^dceil) in cross-multiplied form.
The necessary per-chart/per-field lists are supplied finite lists
of distinct witnessed labels; the affine lemma bounds their size. No
tuple count is assumed for a wholly legal affine chart.

The separate Segre/concatenation rank lower bound, Gaussian elimination
certification, native configuration legality, local chart transition
and reset checks, and richness or coverage of actual fixed-D replies
remain outside the mechanization. In particular the theorem does not
force actual data to contain any specific number of distinct tuples.

Checked Lean 4.26.0 / Std, importing Z361:
```sh
mkdir -p /tmp/atg-lean425
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean425/EncodingCount.olean research/atg/proofs/EncodingCount.lean
LEAN_PATH=/tmp/atg-lean425 "$L" research/atg/proofs/AffineOneHot.lean
```
Exit 0. `affine_label_bound` and `projected_label_bound` report
`[propext, Quot.sound]`. `observed_tuple_bound` and
`chart_cover_bound` report `[propext, Classical.choice, Quot.sound]`.
No sorry or custom axioms.
