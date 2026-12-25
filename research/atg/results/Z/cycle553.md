# Z553 — finite pattern interpolation and relative prefix escape support

**Status: Lean-checked finite Boolean interpolation, with a direct
majority/minority construction and relative feature-space escape
implication.** This verifies a threshold underlying R542/PI212.
It is not a native witness acquisition, a quotient-dimension
algorithm, or a proof that original D selects any escaping word.

Let an arbitrary list of (N) old-prefix bit patterns in the
(n)-cube be supplied, together with any Boolean predicate on those
patterns. The interpolation theorem requires only
[
N<2^{b+1}
]
(equivalently (b\ge\lfloor\log_2 N\rfloor) for nonempty samples).
It permits repeated list entries, provided the target is a function
of the pattern itself. When the pattern list has distinct entries
this is exactly the distinct-pattern threshold.

`proofs/PatternInterpolation.lean` imports Z529's actual recursive
multilinear polynomial and squarefree monomial semantics.
It proves `interpolate_small` by a direct induction on the
coordinate dimension, rather than assuming a greedy staircase
basis or invoking a rank theorem:

1. At degree zero there is at most one supplied pattern, so a
   constant fits.
2. Project the actual supplied list to its two leading-coordinate
   fibers; their true list lengths add to (N).
3. Fit the larger fiber on the remaining coordinates by induction
   at degree (b). The smaller fiber has fewer than (2^b)
   entries, so fit the residual disagreement there at degree (b-1).
4. If the false fiber is the larger one, combine the baseline and
   correction as (p(z)\oplus xq(z)). If the true fiber is larger,
   use (p(z)\oplus(1\oplus x)q(z)).
   Both genuine recursive polynomials have degree at most (b)
   and agree at every supplied pattern. Empty fibers are permitted.

The helper `zero_any_degree` proves that a semantically zero
recursive polynomial satisfies every degree cap;
`degree_mono` verifies monotonicity of the degree cap.
The actual list fibers and their length partition are checked.
Thus no predicate rank, low-degree approximation or favorable
pattern geometry is assumed.

`toTerms` expands the fitted recursive polynomial into actual
squarefree support masks. `toTerms_eval` proves the expansion has
the same XOR evaluation, `toTerms_zero` proves the zero polynomial
expands to no terms, and `toTerms_degree` checks every expanded
monomial respects the degree cap. Consequently
`monomial_interpolation` proves every Boolean predicate on fewer
than (2^{b+1}) supplied patterns agrees there with an actual XOR
of squarefree monomials of degree at most (b).

The final section defines a relative Boolean function space on
a supplied sample of successful rows. Its explicit assumptions are
zero membership, XOR closure, and membership invariance under
agreement on that sample. If the actual old-prefix projection of
each sampled row belongs to the supplied pattern list, then
`prefix_space_cover` proves:
if every degree-at-most-(b) actual squarefree prefix conjunction
lies in the relative joint-feature space, **every** predicate
factoring through the old prefix lies there.
`prefix_escape_support` is the contrapositive: a genuinely
escaping prefix predicate forces at least one actual squarefree
prefix conjunction of at most (b) coordinates to escape.
This is an existence implication over the specified relative
space, not a claim the original native D selects the altered
word or that a particular escaping representative is shortest.

The interpolation construction supplies existence and a concrete
recursive description; its proof is not a polynomial-costed
interpolation algorithm, nor does it establish the R542 graded-lex
staircase/downward-closed basis itself. PI212's full quotient rank
filtration, independent quotient basis cardinality, dual
dependencies and actual native source predicates remain separate.
Actual successful histories, original-prefix truth/positivity,
encoded rank-space membership and fixed-D provenance must still be
verified. No arbitrary source rank, trace totality, or original
endpoint nonproof is inferred.

Checked Lean 4.26.0 / Std with Z529:
```sh
mkdir -p /tmp/atg-lean553
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean553/BooleanCubeDistance.olean research/atg/proofs/BooleanCubeDistance.lean
LEAN_PATH=/tmp/atg-lean553 "$L" research/atg/proofs/PatternInterpolation.lean
```
Exit 0. `interpolate_small`, `predicate_interpolation`,
`monomial_interpolation`, `prefix_space_cover`, and
`prefix_escape_support` report `[propext, Classical.choice, Quot.sound]`.
No sorry/custom axioms. Empty/unused-pattern and simp warnings only.
