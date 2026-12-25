# Cycle 1078 — PI987 sharp 2-local/3-local finite-field theorem completed in Lean

## Actual all-input theorem (upper)

**PaperIVLocal1078Extension.matched_in_quadratic_quotient**:
For any finite field F, any finite set V of projective-line factors, any
indexed family I of literal unary linear or binary bilinear forms over F,
and any injective mapping owner:I→V sending every row to one incident
factor, there exists an irreducible polynomial g over F of degree exactly
two and one simultaneous projective point in the genuine quotient field
AdjoinRoot g satisfying ALL rows. Every factor has nonzero homogeneous
coordinates. No component, matching decomposition, root field, point,
cycle, topological ordering, rank assumption or ancillary witness is
supplied (only the owner injection and support property).

Proof modules:
* **PaperIVLocal1078Orbits.lean**: actual parent map on finite type admits
  genuine simple cycle, using finite pigeonhole on iterates and minimal
  period. The extracted finite orbit is injective before closure.
* **PaperIVLocal1078CycleAssign.lean**: extract actual indexed rows from
  Cycle1077 closed coordinate array (length n+1, repeated endpoint), then
  use inverse of injective orbit index to obtain one consistent point
  function on the original vertices. Traverse child-to-parent with
  transposed coefficient rows, so physical equations retain orientation.
* **PaperIVLocal1078Solve.lean**: exact owner-indexed rule per vertex,
  free/unary/binary. Strong induction on Finset of remaining factors
  maintains that each assigned factor's row holds and every dependency
  is already assigned. If a new rule has no remaining dependency, extend
  its actual coordinates without changing old factors or old rows; else
  the remaining parent map is internal and has a simple cycle. Solve
  the cycle with the actual cycle theorem and attach it as a block.
  Strict decrease of remaining Finset, and all eventual rows satisfied.
* **PaperIVLocal1078Matched.lean**: actual raw row family with owner
  injection, orient left/right exactly via transpose, select the unique
  assigned row at each vertex (or free), recover all original row
  equations from the proven owner-indexed theorem. Includes rank-zero,
  parallel, singular and isolated cases. No graph decomposition supplied.
* **PaperIVLocal1078Extension.lean**: construct a real degree-two extension
  from *any* finite base field: x↦x²−x takes 0 and 1 to the same value,
  so by finiteness misses a value c; then T²−T−c has no root, and an
  irreducible factor must have degree two (degree one would give a root).
  AdjoinRoot field, power basis, exact finite cardinal |F|², and the
  checked all-input theorem supply the required common field and assignment.
  No parity/odd-characteristic assumption.

This fully discharges the ordinary algebraic/finite combinatorial upper
theorem of PI987 §5 at the level of the actual homogeneous row relation.
It is stronger than only a graph decomposition or a supplied-cycle
kernel. The proof is noncomputable Lean choice; it is not a formally
certified logspace output algorithm. Standard logspace implementation
in PI987 remains an ordinary argument.

## Actual degree-sharp lower (three-local)

**PaperIVLocal1078ThreeInput.finite_family_degree** and
**finite_family_witness**: the actual 2(n+1) equation/2(n+1) projective line
family over F5 with supplied identity assignment forces degree divisible
by 2^(n+1) for every genuine finite field F_(5^d) containing a point, and
has a genuine point over exactly F_(5^(2^(n+1))). All nonterminal recurrence
rows have exactly three distinct labels; equality-copy and final rows are
binary. Row evaluation depends only upon the specified literal support.

* **PaperIVLocal1078Three.lean**: actual homogeneous copy equality, recurrence
  z.u*x.v*y.v=z.v*x.u*y.u and final x.u*y.u=a*x.v*y.v. Copy equality of nonzero
  projective representatives supplies a nonzero explicit scale; cancellation
  reduces each block to the actual square-plane incidence from the
  already-checked PI1016 kernel. No affine chart is assumed; the earlier
  boundary-exclusion proof applies. Converse constructs actual duplicated
  line coordinates from a root of T^(2^(n+1))−a. Use the already verified
  FivePowerDegree/FivePowerPath for exact degree divisibility, lower bound,
  and genuine irreducible quotient witness.
* **PaperIVLocal1078ThreeInput.lean**: finite index Fin(n+1)×Bool for rows and
  factor slots, actual row support and cardinality ≤3, every nonterminal
  recurrence has cardinality 3, actual support locality, supplied identity
  matching and critical equal cardinalities, actual finite row evaluation
  iff the entire homogeneous point relation, lower degree and witness.

The existing Cycle1077 degree-two sharp two-local F5 example remains valid
and checked. Combined with Cycle1078's upper theorem, this proves the
precise dichotomy for flat field degree in all matched unary/binary systems
on projective lines vs explicitly matched 3-local critical families.
The mixed P¹/P² binary path of PI1016 remains the separate checked
dimension-sensitive exception.

## Limits and prior

This is ordinary mathematics formalized in Lean, not an internal proof
of bounded-arithmetic field/graph algorithms. The literal flat coefficient
certificate independence via polynomial-length cuts remains a separate
model argument (PI987/PI1016); no actual cut/old-language verifier or
complete proof-theoretic independence theorem is formalized by these
modules. Arbitrary 3-local system existence from multihomogeneous
intersection theory, exact Bézout/SDR count, transversality, and arbitrary
compressed symbolic tower behavior remain prose-level/not claimed here.
For this hard family, output degree grows exponentially; the relation
is not polynomially balanced for complete flat field records. No
unrestricted P vs NP, approximate PRODSAT or encoding-invariant result.

Closest prior: Aldi–Gharibian–Rudolph,
[An Unholy Trinity: TFNP, Polynomial Systems, and the Quantum Satisfiability Problem](https://doi.org/10.4230/LIPIcs.ITCS.2026.7),
especially Theorems 36 and 45 and Corollary 46, plus the classical
2-QSAT transfer methods (Bravyi 2006 and de Beaudrap–Gharibian 2016).
The matched homogeneous existence and local sparse univariate encoding
are close prior ingredients, not claimed novel. The exact finite-field
degree threshold with flat witnesses, its bounded-arithmetic application
and the actual checked algebraic comparison are the project's focus;
external novelty and publication priority remain to be reviewed.
