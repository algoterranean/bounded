# Z521 — integer polynomial root bound and exact multi-point fingerprints

**Status: finite exact root-count and multi-evaluation product theorem
checked in Lean for PI208.** This does not assert a bit-level
fingerprint circuit, small treewidth, EF transport, or actual
ground-stage satisfiability.

In `proofs/PolynomialRoots.lean` a signed integer polynomial is
represented by its actual finite coefficient list in increasing
degree order, with recursive Horner evaluation. A nonzero polynomial
means not all coefficients vanish (trailing zeros are permitted).

- `quotient` constructs a signed coefficient list for the exact
  divided difference about (r), with one fewer coefficient.
  `divided_difference` proves directly by distributivity and list
  induction
  [
  p(x)-p(r)=(x-r)q_r(x),
  ]
  without polynomial division, field interpolation, or an abstract
  root-count theorem.
- `quotient_zero_implies_zero` proves that if (r) is a root and
  the constructed quotient has all coefficients zero, then the
  original polynomial is also zero.
- `polynomial_root_bound` inducts on the number (N) of
  coefficients. If the polynomial is nonzero and has a list of
  distinct integer roots, then the root list length is strictly
  less than (N). Remove the first root using the exact divided
  difference; every other distinct root remains a quotient root
  by integer cancellation, the quotient is nonzero, and its
  coefficient length is smaller.

The second part imports Z513's actual characteristic-product
coefficient lists. `coefficients_monic` proves a product of (m)
factors has (m) lower coefficients followed by leading coefficient
one. For two such products with equal (m), the leading coefficients
cancel; the difference of their lower coefficient lists is a signed
polynomial of length (m). `difference_eval` verifies its actual
evaluation is the difference of the lower polynomial evaluations.

`multiple_evaluations_coefficients` therefore proves that equality of
two (m)-factor products at any (m) distinct integer evaluation
points forces equality of the full coefficient lists. If the
difference were nonzero it would contradict the checked strict
root-count bound. `multiple_evaluations_perm` applies Z513's genuine
coefficient/root-multiplicity result to conclude the two original
record-code lists are truly permuted, with repetitions counted.
The large-base theorem is used only as a previously proven
coefficient-to-multiplicity lemma in this proof, not as an evaluation
requirement of the new fingerprint.

**Concrete small-point grid.** `natural_grid_iff` specializes this
to the distinct natural grid (0,1,\ldots,m-1), proving the exact
equivalence
[
[\forall i<m,\ \prod_j(i+a_j)=\prod_j(i+b_j)]
\iff [A\text{ is a permutation of }B].
]
The natural-product evaluations are checked to agree with integer
evaluation at the matching nonnegative points. No random sampling,
probabilistic collision estimate, or large numeric evaluation point
is used. The empty-list case is included.

`natural_grid_magnitude` additionally proves that if every record
code is at most (U) and (m+U\le2^w), then each grid evaluation
product is at most (2^{wm}). Each exact nonnegative product
therefore needs at most (wm+1) bits, in contrast to the single
large-base dominance evaluation. This is a magnitude theorem,
not a costed circuit construction.

These results supply deterministic exact multiset equality for the
PI208 multiple-product encoding. A faithful whole-record serialization
must still be supplied (Z513's explicit decoder lemma), all actual
record occurrences retained, and the sorted adjacent checker
established (Z497). The particular arithmetic circuits and their
gate uniqueness/provenance, bitwidth and graph decomposition,
literal EF proof transport, and actual finite-stage valuations remain
separate obligations. No all-stage nonzero count or original endpoint
nonproof follows from the fingerprint alone.

Checked Lean 4.26.0 / Std with Z513:
```sh
mkdir -p /tmp/atg-lean521
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean521/ProductFingerprint.olean research/atg/proofs/ProductFingerprint.lean
LEAN_PATH=/tmp/atg-lean521 "$L" research/atg/proofs/PolynomialRoots.lean
```
Exit 0. `polynomial_root_bound` and `natural_grid_magnitude`
report `[propext, Quot.sound]`; `multiple_evaluations_coefficients`,
`multiple_evaluations_perm`, and `natural_grid_iff` report
`[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms.
Unused simp warning only.
