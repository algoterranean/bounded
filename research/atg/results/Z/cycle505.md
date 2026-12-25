# Z505 — exact binomial gap forget, introduce and overlap join identities

**Status: finite natural-number identities verified in Lean for the
PI206 order-aware binomial gap basis.** This does not mechanize the
full bag-state counting DP, a particular graph decomposition,
actual stage satisfiability, or a bound on its width.

`proofs/BinomialGaps.lean` imports Z377's actual Pascal-defined
(inom nk), including out-of-range zero, and constructs explicit
finite sums (operatorname{sumRange}(f,N)=\sum_{i=0}^{N-1}f(i)).
All identities are integer arithmetic; no division or analytic
approximations are assumed.

**Forget anchor.** An ordered gap of numeric capacity (N) can select
a forgotten anchor in position (x), leaving (x) colors to its
left and (N-1-x) to its right. The theorem `forget_anchor` proves
[
\sum_{x=0}^{N-1}\binom{x}{a}\binom{N-1-x}{b}
=\binom N{a+b+1}.
]
This covers zero or insufficient gaps. The proof derives the exact
Pascal recurrence of the left finite sum under (N\mapsto N+1),
handling (b=0) separately, then inducts on (N). In particular the
forgotten anchor contributes the extra degree one.

**Introduce/split.** The theorem `vandermonde` proves
[
\operatorname{convolution}(A,B,k)
=\sum_{i=0}^k\binom Ai\binom B{k-i}
=\binom{A+B}k.
]
The theorem `introduce_anchor` then derives
[
\binom{A+B+1}{k+1}
=\operatorname{convolution}(A,B,k)
+\operatorname{convolution}(A,B,k+1).
]
The two terms distinguish whether the newly distinguished anchor
was selected by the original private color subset. Both identities
follow from explicitly reindexed finite sums and Pascal recursion.

**Join with overlap.** Rather than assuming that private color sets
from the two children are disjoint, define the nonnegative integer
coefficient (U(u,a,b)) by the explicit recurrence for assigning
each of (u) occupied union colors to left-only, right-only, or both.
Its base is (U(0,0,0)=1) and all other zero-union entries zero.
For positive counts,
[
U(u+1,a+1,b+1)=U(u,a,b+1)+U(u,a+1,b)+U(u,a,b),
]
with the natural one-sided zero-count recurrences. These recursive
coefficients suffice for the DP; their factorial/multinomial closed
form is not separately mechanized.

The generic verified Pascal finite-sum transfer and the above
three-way recursion prove `join_overlap`:
[
\binom na\binom nb
=\sum_{u=0}^{n}\binom nu U(u,a,b).
]
This is the exact overlap-aware product in the binomial basis; it
permits sharing private colors across children. The theorem
`unionWays_past` proves (U(u,a,b)=0) when (u>a+b).
Together with Z377's out-of-range binomial zeros,
`join_fixed_support` strengthens the formula to
[
\binom na\binom nb
=\sum_{u=0}^{a+b}\binom nu U(u,a,b).
]
Thus the coefficient support is independent of numeric gap size
and degree adds under products. This is the finite basis property
needed for the actual symbolic PI206 join rather than a diagonal
sequence of computations for each gap budget.

These identities supply the precise arithmetic update ingredients,
not the full order-aware bag recurrence. PI206 must independently
justify actual high-level order-only factor semantics, separator
order gluing, decomposition, per-gap degree/support accounting,
interactions with introduced/forgotten variables, Boolean counts,
root spectrum/factorial normalization, and the actual finite ground
PV constraints. A different encoding with numeric successor tests
does not automatically meet these hypotheses. The result does not
imply a small graph width, polynomial-time full-stage algorithm, or
nonzero count for any particular genuine stage.

Checked Lean 4.26.0 / Std with Z377:
```sh
mkdir -p /tmp/atg-lean505
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean505/BinomialRatio.olean research/atg/proofs/BinomialRatio.lean
LEAN_PATH=/tmp/atg-lean505 "$L" research/atg/proofs/BinomialGaps.lean
```
Exit 0. `forget_anchor`, `vandermonde`, `introduce_anchor`,
`join_overlap`, and `join_fixed_support` report
`[propext, Quot.sound]`. No sorry/custom axioms. Unused recursive
pattern-variable linter warning only.
