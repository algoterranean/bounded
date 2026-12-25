# Z393 — concrete finite partial-path placement and residual matching count

**Status: Lean-verified concrete enumeration, with graph-level transport
and anchoring/recovery still outstanding.**

In E316, fix (p) disjoint named partial paths and a layer of (ell)
free vertices. The path's slot in this layer is either a fixed vertex
or a hole. Already placed vertices must be distinct and in the
layer's vertex list. Z393 formalizes that actual placement problem as
a finite list of options, not just the arithmetic expression assumed
in Z369.

`proofs/PartialPathFill.lean` constructs the placement enumerator:
erase all fixed vertices from the universe, walk through the
path-indexed slots, and whenever a slot is vacant choose a currently
available vertex and erase it before processing the next slot. It
proves:

- Erasing fixed vertices preserves distinctness and has exactly the
  stated set difference and length, given the fixed vertices are a
  distinct subset.
- Every enumerated row respects every already fixed position, has the
  original length, contains no repeated vertices, and uses only
  original vertices. The list of completed rows is itself duplicate-free;
  distinct choice branches have distinct first filled entries.
- If (h) slots are missing, its exact size is the falling factorial
  ((ell-p+h)_h), by counting the concrete flatMap branches and
  proving each erase reduces the available list by one. The
  `fall_lower` theorem then derives the lower bound
  ((ell-p)^h). The combined theorem is `row_completion`.
- The Cartesian table enumerator across independent layers is
  duplicate-free and has length the exact product of row counts.
  `tables_product_bound` proves the resulting lower bound
  ((ell-p)^{sum h}) for uniform slack across the layers.
- Zipping adjacent completed rows in the named-path order produces
  a partial matching: both endpoint projections are duplicate-free,
  via `zipping_partial_matching`. Thus the distinct path vertices
  do not cause conflicting edges.
- Setting every slot to a hole and filling from the entire residual
  vertex list gives an actual duplicate-free list of permutations
  (distinct lists of full residual length using only the original
  vertices). Its exact size is the recursively defined factorial,
  via `residual_permutations`.

For E316's (k+1) layers and (p) nonempty disjoint path components,
if a component occupies a contiguous interval containing (u_i)
edges, it has (u_i+1) occupied vertex slots. Therefore the number
of holes across layers is (p(k+1)-sum_i(u_i+1)=pk-u). In that
representation, the table theorem supplies the required
((ell-p)^{pk-u}) count of disjoint named path placements and the
residual routine supplies ((ell-p)!) choices for each residual
layer matching. These pieces are considerably closer to the actual
extension construction; no assumed falling-factorial or factorial
cardinality enters the layer proofs.

The graph-level composition remains to be formalized: identifying the
partial path components in the graph, proving contiguous-interval slot
accounting, adding the residual matchings in each layer, and verifying
that each distinct placement/residual choice gives a distinct full
graph (the path components anchor their named paths, which is important
for this final injectivity). No claim is made that Z393 alone formally
establishes the full E316 incidence lower bound or its bounded-arithmetic
version. Z369 and Z385 remain conditional on that final graph-level count.

Checked with Lean 4.26.0 / Std, no local imports:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/PartialPathFill.lean`.
Exit 0. `row_completion` and `residual_permutations` use
`[propext, Classical.choice, Quot.sound]`; `tables_product_bound`
uses `[propext, Quot.sound]`; `zipping_partial_matching` uses
`[propext]`. No sorry or custom axioms. Unused section-variable
linter warnings only.
