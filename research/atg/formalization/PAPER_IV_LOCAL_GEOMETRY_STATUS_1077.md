# Cycle 1077 — sharp exact flat-field locality, PI987 and PI1016

## New actual Lean kernels

Pinned Lean 4.26.0 + Mathlib, no new axioms, admits or sorries. The exact
source modules below use real homogeneous coordinates, finite fields, nonzero
line representatives, actual quotient fields and actual polynomial arithmetic.

* **PaperIVLocal1077.lean**: exact two-by-two determinant/product, matrix action
  nonzero, full-rank bilinear row iff projective transfer, arbitrary endpoint
  extension, singular row neutral endpoint (including rank zero), transposed
  row, monodromy and literal homogeneous binary quadratic fixed condition,
  full path composition, singular closing edge and nonsingular cycle theorem.
  The nonsingular theorem requires a root only of the one actual monodromy
  quadratic when its leading coefficient is nonzero, not that the finite
  extension is quadratically closed over itself. If that coefficient vanishes,
  the point at infinity works.
* **PaperIVLocal1077Finite.lean**: every positive-degree polynomial of degree
  at most two over any finite base field F has a root in any supplied finite
  extension E/F with |E|=|F|². Actual irreducible factor g, genuine AdjoinRoot
  field, finite cardinal |F|^deg g, Frobenius exponent, divisibility into
  X^(|F|²)-X, actual splitting in E, and a genuine mapped root. No odd-
  characteristic assumption: characteristic two included.
* **PaperIVLocal1077Cycles.lean**: actual mapping of coefficients and
  monodromy into that one common E; arbitrary-length cycles with rank-zero
  or singular edge ANYWHERE, including parallel rows, via rotation of exact
  paths; all regular cycles by the actual quadratic-root theorem. The final
  theorem any_cycle_extension proves ∃ x, Rows(mapped rows) x x, with every
  intermediate projective representative nonzero and all rows satisfied.
* **PaperIVLocal1077Sharp.lean**: actual two parallel bilinear equations on a
  pair of projective lines have a point iff a given monic quadratic has a
  scalar root; no assumed affine chart. Explicit F5 example with x²=2:
  equality row and quadratic row admit no F5 point (finite kernel decision)
  but admit a point in the genuine field WitnessField 0 (cardinality 25,
  irreducible polynomial T²−2), with literal supplied matching of the two
  rows to the two distinct line factors. This obtains sharp degree TWO.
* **PaperIVLocal1077Attachments.lean**: actual unary row solver, free root,
  attachment to already represented actual index with binary row; arbitrary
  supplied parent-before-child order constructs all new assignments and
  preserves the previous exact anchor list. This implements branches after
  the cycle/root is chosen. It does not assume a supplied output point.

* **PaperIVLocal1077Arrays.lean**: converts the recursive literal row path
  into an actual list of factor representatives of exact length rows+1,
  with matching first/last representatives in the closed case and all
  consecutive rows checked. No presumed coordinate chart or omitted
  endpoint.

## Proposition and proof scope

PI987 §5's ordinary proof supplies the remaining graph combinatorics: a
capacity-one matching injectively assigns every edge/loop row to a factor.
For each connected component that yields edge count ≤ vertex count; a
connected multigraph is either isolated, a tree, or unicyclic (parallel
edges and unary loops included). Choose roots and orient attachments away
from roots/cycles, transposing matrices for reversed edges. The arising
parent-before-child order satisfies the checked attachment premise. Each
non-unary cycle can be solved over the same E of degree two by the checked
cycle theorem. A tree or unary-loop component needs no extension at all
if its root is chosen over the base field. Since the finite extension can
be chosen once for all components, no least-common-multiple growth occurs.

The graph decomposition and construction of a topological attachment order
from an arbitrary matching input remain ordinary prose arguments, not checked
graph-data extraction in this cycle. Existence of an extension of degree
two over every finite field is classical; the new all-field theorem is
universally quantified over actual finite F and E with Algebra F E and
the exact shared cardinal relation. The sharp F5 extension exists
unconditionally in Lean.

PI1016 is already genuinely checked in BilinearPath.lean, FivePowerDegree.lean,
FivePowerQuotient.lean, FivePowerPath.lean: the purely binary mixed P¹/P² path
over F5 is equivalent to an actual binomial root, requires degree divisible
by 2^(n+1), and has explicit minimal-degree quotient field witness. Its
support graph is a path after ignoring parallel rows; precise critical
capacity matching, intersection count and transverse scheme proof remain
ordinary prose. This is not a new variant of PI1016 but a formalization of
the sharp upper/lower comparison. It shows field degree can be exponential
already at binary locality after increasing factors from lines to planes.

## Prior and limits

See PI987 and PI1016 for 2026 Aldi–Gharibian–Rudolph,
[An Unholy Trinity: TFNP, Polynomial Systems, and the Quantum Satisfiability Problem](https://doi.org/10.4230/LIPIcs.ITCS.2026.7),
particularly Definition 33, Theorem 36, Theorem 45 and Corollary 46.
The matched local homogeneous existence principle and techniques converting
high-degree univariate roots to local multilinear constraints are close
prior; elementary transfer and cycle closure methods also overlap 2-QSAT
algorithms. No external novelty claim is made for these ingredients.

The exact size obstruction here requires ordinary complete flat coefficient
field representation. It is not a polynomially balanced relation for the
mixed path. Polynomial-size symbolic variable-depth towers, arbitrary
implicit points, complex approximate PRODSAT, unrestricted P vs NP, or
internal bounded arithmetic equality of encodings are not addressed.
The formalized conclusions are ordinary Lean field theorems. The
nonstandard polynomial-cut independence proof for the literal representation
and the arbitrary supplied-matching Chow-ring theorem are separate prose
results. No proof of the full bounded-arithmetic model consequence is
claimed by these kernels.
