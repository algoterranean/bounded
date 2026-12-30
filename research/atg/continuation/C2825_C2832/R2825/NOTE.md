# R2825 — affine rank of essential-repeat Horn-backdoor projection

No BRCP/coverage, paid escape, hull, altered D or global SAT search
hypothesis. This combines R2817's free stage-clock metadata,
R2809's effective source-DAG cut, and D2818's actual Horn deletion
algorithm into a concrete proof-source affine normalization. It
permits a LARGE Horn backdoor but small affine dimension of its
projected later witness. No general arbitrary PV normalization
or unrestricted independence result.

## 1. Deterministic first-context structural domain

Given actual legal raw CNF F, construct D2818's graph of distinct
positive variable pairs co-occurring in a clause. Deterministically
scan graph edges in lexicographic order, greedily take an edge
whose endpoints are both unused, and let B be all selected endpoints.
This maximal matching's endpoints cover all edges (if an uncovered
edge remained, it would have been selected when scanned), so deleting
assigned literals from B and satisfied clauses leaves a Horn CNF.
B may have size comparable to all variable names; this is only
an ordinary FP deletion-set construction, not a small-backdoor
finding assumption. Unary raw names pay all width and graph data.
Use actual original variable coordinates and genuine final
marked width as D2818. For ANY assignment on B, Horn forward
chaining decides the residual and if satisfiable supplies the
least residual witness; merge with fixed B values at the original
full width and verify via actual RawParser.verify. Polynomial
in literal F per branch; an empty residual/unused names are
handled with appropriate default false values. This is the
standard Horn algorithm, not new SAT complexity.

Partition B into disjoint blocks B_2,B_3 using any fixed FP
rule in first context (possibly one block empty). Consider an
affine image for block B_p over F_p, p=2 or p=3:

    A_p(v) = c_p + M_p v,

with all actual field coefficients explicitly paid and fixed
given first context, summary and metadata, and v a formal
vector of unknown future observations. The actual later
witness's B_p projection may come from Boolean-valued v,
or field-valued observations; extend the domain to all F_p
without requiring these choices attainable by a real history.
This only overapproximates; any eventual output is checked.
For F3 discard candidate backdoor values not in {0,1}. Blocks
may share source observations; allowing independent choices
for the two ranges again only overapproximates and cannot
exclude the true projected witness.

Gaussian elimination on actual columns of M_p yields a
basis of its image and rank r_p. Invariant: each new
column is reduced by previous normalized pivot columns; a
zero remainder was already in span, otherwise the normalized
new pivot is a nonzero scalar of a difference with that
span, preserving the span of processed columns. Independent
pivot indices give rank and exact enumeration by all p^{r_p}
basis coefficient vectors. Ordinary polynomial field operations
since fixed p, all explicit dimensions physically paid.
Thus enumerate at most 2^{r2}3^{r3} combined candidate
assignments on B and Horn-complete each. If ANY SAT
witness has its B_p projection in respective affine image,
a true projected assignment is covered and residual is SAT,
so Horn yields some actual valid full witness. No need
recover that witness's other coordinates, nor certify
ambient UNSAT when search fails. All outputs verified in raw F.

This strictly improves small backdoor VC-based search on its
explicit domain: B may be arbitrarily large with r2+r3 small.
Example physical CNF in controls has 30 variables and one
clause containing all 30 positive names, plus Horn implications
from x0 to others. Positive-pair graph is K30, minimum VC=29,
canonical B=30. Split B in half; block affine image span of
all-one vector in each field has rank1 in each, contains
actual all-ones satisfying assignment; verified witness found
in two tested mixed branches. Not a global SAT rank bound.

## 2. Effective projected source-DAG transformation

Take an actual finite Herbrand/KPT source of original
D as R2817/D2810. At first occurrence i of literal F, form B.
For each possible later repeated-witness candidate term w_j,
attempt the following finite syntactic compilation of its
projection onto ONLY B (not whole witness).

- Use R2809 backwards dependency cone of these actual output
  ports, discard other output bits.
- Retain all data known at actual first context as constants,
  including observed previous packets in full. Later exact
  stage-dependent elapsed/clock/rank metadata can be enumerated
  at constant extra stage/sign choices, as R2817. Later full
  raw sizes/widths must be known/charged summary or fixed
  polynomial-d bounded enumerations, not silently inferred.
  Additional arbitrary short observations of future packets
  may be represented by h(d) charged bits.
- Replace remaining future content observations at cut vertices
  by independent formal field inputs of specified finite width,
  allowing more values than actually attainable. Examples
  are individual bit projections (even if observed address
  was adaptive), or bounded-width words. The compact projected
  DAG must have explicit size polynomial in actual first
  context and summaries/metadata, and be constructible in that
  time. No scanning a physically larger future record or
  constructing its exponentially large bit circuit at this
  stage. Opaque nonlinear subcomputations can be cut into
  bounded-width symbolic leaves, with rank cost below.
- Accept affine operators on symbolic signals: addition
  over the indicated field (XOR for F2), multiplication by
  first-context known scalar, constants, fixed slicing/
  permutation/concatenation of coordinates. Reject routes
  requiring a product of unknown signals, unknown coefficient,
  or unhandled source operation unless their output has been
  explicitly represented as a further compact cut leaf.
  Known first-context arithmetic can be arbitrary ordinary FP.
- Process this projected DAG in topological order. Each symbolic
  gate yields its row (constant,coefficients); addition adds
  rows, known scalar multiplies row, constants and input basis
  rows initialized. By direct gate induction the original
  actual projected witness, under the actual future observation
  values, lies in the resulting affine image. The precise
  computation is ordinary polynomial time in explicit compact
  DAG dimensions. There is no rank inference from whole proof
  size. Reduction to image basis and image enumeration then
  gives the actual first-context decoder of §1. For shared
  observations between blocks, independent finite-field range
  enumeration remains a safe overapproximation after Boolean
  filter and actual Val.

This is a constructive normalization on a concrete literal
source syntax class, not just postulating arbitrary short
decoder. Rank can be far smaller than number of observations
or bitlength of full later witness. Nonlinear dependence
outside B is immaterial because Horn completion supplies
the rest. Conversely an arbitrary proof term can use
unrestricted large/nonlinear content in its B projection and
fail this compilation. Some fixed LPV functions have no known
compact affine expansion; the transformation may reject them.
One cannot conclude from external cardinality alone that
such a compact symbolic source exists.

## 3. Integrated essential-repeat theorem and cost

For each first occurrence, enumerate permitted summaries of
length h(d) plus actual computable metadata possibilities of
R2817, and all fixed r later witness DAG templates. Compile
their B projections as above; for each valid output map with
r2+r3≤k(d), enumerate image and Horn-complete. Include current
submitted witness unconditionally; also optional D2818 simple
small-cover algorithm. If template fails compact formation
or rank check, discard that candidate map. Only actual true
later metadata/summary must admit a compact map of the stated
rank containing the actual later verifying projection. No
requirement other guessed paths satisfy rank cutoff. Pay
2^{O(h+k)} polynomial time in actual first-context data, plus
poly(d) metadata possibilities, because each field fixed and
r finite. Greedy selection chooses first actually verifying
full assignment or default NO. This supplies a real
first-context menu as D2810, with selector code computed by
actual symbolic compiler rather than guessed witness program.

Use R2817 exact stage durations L_i=C_i(h+k+ceil log(d+2)+1),
with proof/source-fixed increasing constants C_i sufficient to
pay actual earlier replay, input/output gate formation and
Horn checks, plus fixed external native compiler overhead.
Actual first histories T_i public binary metadata computed
before enumeration. A phase compares external F with generated
G_i only through at most |G_i|+1 prefix bits and rewinds;
if no match, defer actual T_i packet replay to next larger
phase. Same-key repeats reuse actual first history. Thus
no circular physical history cost. For h+k=o(d), or sufficiently
small fixed linear coefficient, largest T_i≤2^d and every
genuine history passes deadline. First-context abstract
projection from later content never reads the future actual
packet; unknown values only enter through finite-field image.

Play actual finite source. First keys pass Q because current
submitted witness tested. Repeated earlier YES always passes.
If earlier NO and a later submitted witness verifies, the
premise supplies an actual compact map covering its B
projection, at permitted rank and metadata. Horn completion
then would have found a verifying assignment at first
occurrence, contradiction. Hence any source with this
projection normalization for every essential repeat cannot
win. Equivalently any winning source on the specified
literal staged solver must reach a SAT repeated conflict
whose actual projection cannot be recovered by these
first-context compact affine rank-budget maps; it may
fail compact compilation, rank, metadata, or have
nonlinear dependence. There is NO standalone lower bound
on tensor rank for all actual proof sources absent a
proven compiler-coverage theorem. No ordinary P≠NP
nonproof under a credible added global assumption follows.

This is an explicit genuine ATG application to a mixed-place
affine source invariant and structural SAT completion, not
a new receipt/certificate coverage premise. It induces D2810's
restricted decoder by actual FPT enumeration, proving a
nontrivial concrete sufficient source class even beyond
small Horn VC. It does not reestablish BRCP or infer all
proofs can be normalized.

## 4. Checks and scope

MixedMenu2825.lean: seven clean kernel prints, ordinary axioms
only, no sorryAx. Checks binary and ternary enumeration counts
and completeness, mixed actual candidate containment, and
literal historical RawParser filtering soundness and completeness.
Field Gaussian elimination and Horn propagation proofs above
are external mathematical arguments, not fully Lean serialized.

affine_horn.py: independently executable actual finite field
symbolic DAG compiler and exact pivot basis enumeration, using
historical raw CNF encoding/verifier. 3,676 coefficient checks
against direct finite-field gate evaluation; 200 exact
field-span comparisons by exhaustive parameter evaluation;
322 actual Horn branch checks and 20 literal witness lifts,
cross-checked against exhaustive restricted SAT on tiny
fixtures. Plus explicit size-30 clique graph backdoor example
above. These are finite controls, not a hardness claim about
that formula or proof-source coverage. Historical D2818
Horn and R2817 staged native compiler reused, not re-counted;
no actual fully integrated native universal interpreter newly
implemented. No novelty claim for Horn deletion, affine
Gaussian enumeration or known field proof systems. No push.
