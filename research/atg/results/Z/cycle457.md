# Z457 — high-order derivative-basis matrix and quotient independence (Lean)

**Status: finite exact Boolean linear-algebra theorem, checked in Lean.**
This verifies the core rank-certificate existence in G447 (with an
alternate row-elimination proof), not a native verifier implementation,
a costed Gaussian elimination routine, or a generic rank bound on
actual fixed D or an arbitrary PV₁ proof.

The supplied data are a list of L actual Boolean support-list
evaluators (f_1,\ldots,f_L), corresponding distinct-support witness
points (p_1,\ldots,p_L), and the triangular checks
(f_i(p_i)=1), (f_i(p_j)=0) for (j<i). Each (f_i) also vanishes
on all evaluator lists of length at most (r). As in Z449, when the
actual verifier is interpreted on membership masks this latter
condition follows from the actual distinct low-weight pool via support
normalization. No property of arbitrary CNF restricted degree is
assumed.

`proofs/DerivativeRank.lean` implements explicit XOR combinations
of Boolean evaluators and proves:

- `triangular_detect` derives by first-point elimination that a
  combination vanishing on every acquired point has all coefficients
  zero. `triangular_independent` gives independence on evaluations
  at distinct support lists.
- A cube is a concrete Z449 derivative descriptor: (r+1) distinct
  direction coordinates, duplicate-free base support, and disjointness.
  Its value is the actual iterated XOR difference. It is additive and
  commutes with Boolean scalar multiplication.
- Choose a cube (c) with (D_c(f_1)=1) using the Z449 high-order
  derivative existence theorem on a nonzero first row. Reduce every
  remaining row (g) to
  [
  g'=g\oplus D_c(g) f_1 .
  ]
  `reduce_combine` proves the exact resulting row-combination
  identity by finite Boolean calculation; `reduce_low` and
  `reduce_independent` prove reduced rows remain low-pool zero and
  independent. Thus induction can continue after an actual row
  operation rather than assuming a nullspace oracle.
- `derivative_basis` inducts on row count, choosing exactly L cubes.
  Any original combination that vanishes on all chosen cubes must
  vanish under the reduced-combination tests on the recursive cubes,
  forcing all coefficients zero. This constructs the full separating
  column family, not merely independent-looking individual high-order
  derivatives.
- `cube_matrix_combination` identifies a derivative of a function
  combination with the explicit GF(2) dot product of its row
  coefficients and the concrete cube-value column.
  `triangular_matrix_kernel` consequently proves that the supplied
  L-row triangular family admits an actual L-column square Boolean
  derivative matrix with trivial left kernel. This is the exact rank
  criterion used by G447; no matrix rank axiom is invoked.
- `triangular_quotient_rank` proves that a combination equal to an
  XOR of degree-at-most-r monomials has all coefficients zero:
  Z449 annihilates every such combination at every chosen cube.
  Hence the L rows are independent modulo low-degree polynomials.

The proof chooses a nonzero evaluation of a reduced pivot row
classically from its established independence. This is a finite
mathematical existence proof; unlike G447's proposed explicitly
costed scan of the original triangular points, this file does not
formalize a polynomial-time search for that pivot or an inverse
matrix algorithm. Each chosen cube individually has the exact Z449
(2^{r+1})-evaluation certificate. The common literal span quotient
dimension (2^\ell-\sum_{j\le r}\binom\ell j), native evaluation
semantics, actual dialogue provenance, joint derivative/history
tensor rank and bounded-arithmetic implementation remain separate
obligations. No claim is made that arbitrary actual replies satisfy a
small high-order rank cap.

Checked Lean 4.26.0 / Std with Z361/Z449:
```sh
mkdir -p /tmp/atg-lean457
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean457/EncodingCount.olean research/atg/proofs/EncodingCount.lean
LEAN_PATH=/tmp/atg-lean457 "$L" -o /tmp/atg-lean457/BooleanDerivative.olean research/atg/proofs/BooleanDerivative.lean
LEAN_PATH=/tmp/atg-lean457 "$L" research/atg/proofs/DerivativeRank.lean
```
Exit 0. `triangular_matrix_kernel`, `triangular_quotient_rank`,
`triangular_independent`, `derivative_basis` and
`triangular_derivative_basis` report `[propext, Classical.choice,
Quot.sound]`. No sorry or custom axioms; unused-variable/simp
linter warnings only.
