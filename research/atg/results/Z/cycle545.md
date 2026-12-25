# Z545 — distinct leading monomial supports and erasure-stable independence

**Status: finite exact Boolean polynomial independence checked in
Lean, including arbitrary erasure masks below the minimum-weight
threshold.** This supports PI211's leading-support rank certificates,
not a theorem that arbitrary old verifier prefixes have a small
polynomial representation or supplied leading terms.

`proofs/LeadingMonomials.lean` imports Z529's finite Boolean cube,
actual squarefree monomial masks and XOR-of-monomials evaluator.
It uses the actual support masks, not floating rank estimates.

- `monomial_self` checks a monomial is true at its own support.
  `subset_degree` proves a monomial true on a given support has
  no greater marked-coordinate count, and
  `subset_equal_degree` proves equality of size in that subset
  relation forces identical support.
- `distinct_monomials_nonzero` derives linear independence of the
  squarefree monomial family: choose an actual smallest support
  from a nonempty duplicate-free term list and evaluate on it.
  Every other support must evaluate false by the subset-size
  argument, while that one evaluates true. No general polynomial
  uniqueness axiom is needed.
- `oddNormalize` is actual XOR cancellation of pairs of identical
  support masks; its result has no duplicates and contains only
  original supports. `oddNormalize_eval` proves preservation of
  the genuine polynomial evaluation using actual erase-once XOR
  identities. `oddNormalize_once` and `once_term_nonzero`
  show any term occurring exactly once supplies a nonzero XOR
  certificate, even when all other terms overlap and cancel.
- A supplied row stores its actual squarefree polynomial term list
  plus a designated leading support. It must have distinct terms,
  its designated lead must occur, and every other term must be
  strictly smaller in the supplied support-rank order.
  `maximal_lead_once` chooses the largest designated lead from
  the actual finite family. With distinct lead ranks, its lead
  occurs in no other row, since every other term is bounded by
  that row's smaller lead. Thus in the raw concatenated family
  polynomial this monomial occurs exactly once, as proved by
  explicit finite list count. Lower terms may overlap arbitrarily.
- `leading_independent` proves every nonempty sublist of selected
  coefficient-one rows has nonzero XOR evaluation on the Boolean
  cube. The actual row-XOR evaluation is proved equal to the
  flattened monomial polynomial. The file also implements an
  injective binary `maskCode` for the actual support masks;
  `leading_support_independent` verifies a concrete ordered-mask
  specialization in which distinct leading supports themselves
  imply distinct lead rank labels. No multiplicative compatibility
  of an arbitrary order is assumed.
- `leading_erasure_independent` strengthens the preceding theorem:
  if every term of every supplied row has size at most (b), and
  the retained-success mask erases fewer than (2^{n-b}) points,
  every nonempty selected row XOR is still nonzero on a genuinely
  retained point. The proof applies Z529's exact moment-erasure
  theorem to the actually flattened selected polynomial.

The final statements are genuine Boolean linear independence
certificates: over GF(2), a nonzero coefficient combination is a
nonempty selection of the independent rows. PI211 can instantiate
the rows with actual represented old-prefix/forced-feature
products whose leading support descriptors, degree cap and
distinctness are checked. This does not prove the descriptors of
arbitrary such products, a special leading order compatible with
overlapping monomial multiplication, a full Hilbert function
formula, or independence of unsupported row families. The native
forced tag positivity/clock/verifier checks, actual old prefix
representations, genuine retained-success mask, and rank
consequence in the desired native feature coordinates remain
separate application obligations.

Checked Lean 4.26.0 / Std with Z529:
```sh
mkdir -p /tmp/atg-lean545
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean545/BooleanCubeDistance.olean research/atg/proofs/BooleanCubeDistance.lean
LEAN_PATH=/tmp/atg-lean545 "$L" research/atg/proofs/LeadingMonomials.lean
```
Exit 0. `distinct_monomials_nonzero` reports
`[propext, Quot.sound]`; `once_term_nonzero`,
`leading_independent`, `leading_support_independent` and
`leading_erasure_independent` report
`[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms.
Unused simp linter warning only.
