# Z529 — exact Boolean cube minimum weight and moment erasure stability

**Status: Lean-checked finite Reed–Muller minimum-weight / erasure
theorem for actual XORs of squarefree monomials.** This is the core
PI209 forced-bit cube rank argument in linear-functional form, not
a proof that the original D supplies a successful tag family or a
mechanization of native trace/assignment semantics.

In `proofs/BooleanCubeDistance.lean`, a cube of dimension (n) is
represented recursively as one Boolean coordinate plus a tail cube.
The actual complete point list is proved duplicate-free, contains
every point, and has length (2^n). The recursively defined
`weight` is proved equal to filtering that genuine distinct list
and counting the marked points.

A recursive multilinear polynomial is
[
P(x,z)=P_0(z)\oplus xP_1(z).
]
The degree-cap predicate says (P_0) has degree at most (b) and
(P_1) has degree at most (b-1); when the cap is zero, (P_1)
must vanish identically. No truth-table rank assumption is made.

- `minimum_weight` proves by induction that a nonzero such
  polynomial of degree at most (b) satisfies
  [
  \#\{x:P(x)=1\}\ge 2^{n-b}.
  ]
  For zero derivative (P_1), the two restrictions agree and
  the smaller-cube nonzero weight doubles. For nonzero derivative
  the cap must permit degree one less, and the actual XOR weight
  inequality
  (w(P_1)\le w(P_0)+w(P_0\oplus P_1))
  bounds the full polynomial weight from below by the derivative's
  inductive weight. The exponent uses natural subtraction, giving
  bound one when (b\ge n).
- `erasure_stability` proves the exact threshold for any arbitrary
  success/retained-point mask: if fewer than (2^{n-b}) distinct
  cube points are erased, and a degree-capped polynomial vanishes
  at every retained point, it vanishes everywhere. Its support
  would otherwise lie inside the erasure mask and contradict the
  minimum weight bound.
- To connect this to actual moment features, a squarefree
  monomial is an ordinary cube bit mask of its selected variables.
  `monomialPoly_eval` and `monomialPoly_degree` implement the
  exact conjunction of those selected variable bits in the
  recursive polynomial representation and prove its degree cap
  from the count of marked coordinates. Coefficientwise XOR and
  `termsPoly_eval` then implement the actual finite XOR of
  squarefree moment monomials, with the cap preserved by
  `termsPoly_degree`.
- `moment_erasure` proves directly that any such degree-(b)
  moment linear functional zero on all retained cube points must
  be zero on the whole cube whenever the erased-point count is
  below (2^{n-b}). This is the exact annihilator-identification
  statement needed for PI209; ordinary finite-dimensional dual
  separation then identifies the retained moment span with the full
  span. That additional abstract rank/dimension theorem and basis
  cardinality are not separately mechanized here.
- `monomial_exact_weight` proves a single squarefree monomial
  has exactly (2^{n-|S|}) satisfying points, showing the weight
  threshold is sharp when a degree-(b) mask exists.

For the native forced fresh-unit cube, the required application
premises remain separate: exactly the genuinely constructed (2^h)
target sign words on the same original machine, checked genuine
success/failure at their prescribed native quadratic clock, and
actual verified output projection onto the forced (h)-bit suffix.
If at most (k-1<2^{h-b}) forced assignments lack successful tags,
the mask obtained from genuine tag success meets the theorem's
erasure threshold. No assumed model fitting, arbitrary D rectangle
coverage, artificial completion of missing outputs, or nonexistent
native traces enter the Boolean theorem. The remaining native
transport, independent moment-basis selection, and original
PV₁/NoRef₂ implications are not proved here.

Checked Lean 4.26.0 / Std, standalone:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/BooleanCubeDistance.lean`.
Exit 0. `minimum_weight`, `erasure_stability` and
`moment_erasure` report `[propext, Classical.choice, Quot.sound]`;
`monomial_exact_weight` reports `[propext, Quot.sound]`,
`weight_counts` reports `[propext]`. No sorry/custom axioms.
Unused-variable/simp linter warnings only.
