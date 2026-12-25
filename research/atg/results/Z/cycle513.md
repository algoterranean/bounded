# Z513 — collision-free deterministic integer product fingerprint

**Status: exact finite algebra and multiset multiplicity theorem
checked in Lean, including a product magnitude bound.** This supports
PI207's existentially sorted-record permutation certificate, not a
bounded-width encoding, EF transport, or actual all-stage SAT proof.

For a list of nonnegative integer record codes (a_1,\ldots,a_N), define
[
P_A(B)=\prod_{i=1}^N(B+a_i).
]
The Lean file `proofs/ProductFingerprint.lean` builds its actual
nonnegative integer coefficient list, in ascending degree order, by
repeated multiplication by (X+a_i). Both natural and integer
evaluation are defined separately with Horner recursion.

- `evalNat_coefficients` and `evalInt_coefficients` prove from
  finite coefficient addition, scaling, and shifting that evaluating
  the actual list gives the corresponding genuine product. The
  integer evaluation permits negative roots.
- `coeff_le_eval_one` proves each nonnegative coefficient is at
  most (P_A(1)), with no assumed absence of cancellation.
  `evalNat_injective` proves same-length coefficient lists with
  every digit strictly below base (B>0) have unique evaluations:
  residue modulo (B) identifies the first digit, then exact
  positive-base cancellation recovers the tail. Consequently
  `fingerprint_coefficients` derives identical coefficient lists
  from equal products at any (B>P_A(1),P_{A'}(1)), for equal
  record counts.
- `coefficient_root_mem` evaluates the equal coefficient lists at
  the negative of the first actual code. The no-zero-divisors
  theorem over integers forces an actual matching factor in the
  other record list. `fingerprint_injective_perm` removes **one**
  such matching occurrence, cancels the positive original factor
  (B+a), and inducts on list length. The strict coefficient bound
  remains true after deletion. The conclusion is a true
  `List.Perm`, preserving exact multiplicity even with repeated
  codes, not merely equality of the sets of codes.
- The converse, `fingerprint_perm`, proves any record-code
  permutation gives exactly the same product.
  `uniform_product_iff` therefore verifies that
  [
  B=(U+1)^N+1
  ]
  suffices for exact collision-free permutation checking between
  **all** equal-size lists of (N) codes at most (U). This is a
  deterministic integer identity, not a probabilistic hash.
- `record_product_iff` lifts the code-list equivalence to actual
  whole record lists under an explicit left decoder for the code
  (a faithful whole-record serialization). Thus every payload and
  origin multiplicity can be carried; a lossy key-only fingerprint
  would not justify this conclusion.
- `uniform_product_magnitude` proves the numeric size bound. If
  (N\ge1), the codes satisfy (U+1\le2^w), and (B) is as above,
  every factor is bounded by (2^{wN+1}), giving
  [
  P_A(B)\le 2^{(wN+1)N}.
  ]
  At most ((wN+1)N+1) bits represent the product exactly. Empty
  records have product 1 separately. This is a magnitude bound,
  not a costed multiplication gate or proof-width analysis.

Combining the proved exact permutation test with Z497's adjacent
equal-key payload check gives the semantic basis of an alternative
existentially supplied sorted-record certificate. The actual
bit-level whole-record code, sortedness constraints, exact integer
multiplication/checker circuit, local gate extension uniqueness,
proof transport and graph-width consequences still need separate
arguments for the actual PI207 encoding. In particular compact
high-level arithmetic factors can have large numeric widths; an
exact deterministic fingerprint alone gives no small treewidth.
The genuine PI203/PV stage clauses and their solver assignments
are unchanged, and no existence of compatible actual stage
valuations is inferred.

Checked Lean 4.26.0 / Std, standalone:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/ProductFingerprint.lean`.
Exit 0. `fingerprint_coefficients`, `fingerprint_injective_perm`,
`uniform_product_iff`, and `record_product_iff` report
`[propext, Classical.choice, Quot.sound]`;
`uniform_product_magnitude` reports `[propext, Quot.sound]`.
No sorry/custom axioms. Unused simp linter warnings only.
