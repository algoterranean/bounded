# Z465 — exact squarefree moment write operators and path-span saturation

**Status: Lean-checked finite algebra, exact certificate semantics and
relative polynomial test transfer for G455.** Not a mechanized native
source automaton, a polynomial-costed saturation implementation, or
a guarantee that actual fixed-D outputs lie in a small moment hull.

`proofs/MomentSaturation.lean` represents a degree-(r) squarefree
coordinate (S) as a canonical strictly descending list of elements
of (operatorname{Fin}(M)), with a checked length bound (r). The
proof derives its distinctness from the order and proves erasure of
a written coordinate preserves both canonicality and the degree bound.
For a bit vector (v), define the genuine feature
(phi_r(v)_S=\prod_{j\in S}v_j), using explicit finite Boolean
conjunction. Its empty coordinate is always one. When (r\ge1),
singleton coordinates recover the original padded output; the
`feature_injective` theorem verifies this.

The actual bit-write operator is defined independently of the
feature identity:
[
(L_{j,b} x)_S =
\begin{cases}
x_S & j\notin S,\\
b\,x_{S\setminus\{j\}} & j\in S .
\end{cases}
]
The proof verifies:

- `all_set_absent`, `all_set_present`, and `feature_set` derive
  the exact monomial write identity by induction on a genuinely
  squarefree index list. No algebraic substitution or linear update
  theorem is assumed.
- `momentSet_zero` and `momentSet_add` prove the concrete operator
  preserves zero and XOR; hence it is GF(2)-linear on the entire
  feature space, not just the set of actual bit-vector features.
- `setBit_commute` and `feature_writes_commute` prove that real
  distinct index writes commute, including in the lifted feature
  space on actual vector features. This is the exact local
  justification for processing chronological-indexed native append
  labels in reordered spatial visitation order. The actual unique
  append-index guard is still a native replay obligation.

The graph-level part defines genuine inductive allowed paths, starting
with an all-zero padded output and updating their actual bit vectors
via the given append/no-op edge labels. A supplied saturation
certificate consists of per-vertex generators and checks:
(1) initial feature is in the starting span; (2) each generator is a
genuine reachable path feature at its vertex; (3) every allowed edge
maps every source generator into its target span.

`Span` is the actual inductively generated GF(2) zero/generator/XOR
closure. The `span_edge` theorem derives propagation of the entire
span from propagation of generators, using the verified concrete
edge linearity. `reachable_in_span` derives by induction on genuine
paths that every reachable moment is in the certified span.
`saturation_exact` proves both inclusions:
[
\operatorname{span}(\text{certified generators at }u)
=\operatorname{span}\{\phi_r(v):v\text{ is reachable at }u\}.
]
In particular authenticity of every generator is necessary for the
reverse inclusion; a larger fabricated point set would not suffice.

Finally a degree-(r) Boolean polynomial is the explicit XOR of
squarefree moment coordinates. Its linearity is proven and
`span_test` derives vanishing on the full span from vanishing on the
generators. `representative_test_coverage` applies this directly to
actual path-output tests: if the target evaluator agrees with such a
polynomial on the reachable source, and its actual values are zero
on all authentic stored representatives, it is zero on all reachable
outputs. The source itself may be a conservative graph; the theorem
is exact for that graph, not necessarily for the smaller genuinely
verifying-output set.

The certificate theorem does not prove existence or termination of a
specific finite independent-basis acquisition algorithm, the
(p\cdot A) acquisition/predecessor bound, canonical index enumeration
size (p=\sum_{j\le r}\binom Mj), or minimum-basis/annihilator
dimension. It does prove the semantic fixed-point equality used in
such an algorithm and the actual write operator from which the
saturation follows. All native profile/frontier/append/replay
conditions, actual D behavior, source moment-rank smallness and
bounded-arithmetic implementation remain separate.

Checked Lean 4.26.0 / Std, standalone:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/MomentSaturation.lean`.
Exit 0. All of `feature_injective`, `representative_test_coverage`,
`feature_set`, `feature_writes_commute`, `saturation_exact`, and
`relative_test_coverage` report `[propext, Quot.sound]`.
No sorry/custom axioms. Unused simp argument linter warnings only.
