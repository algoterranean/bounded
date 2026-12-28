# Cycle 1220 — key-conditioned tensor/affine covers of future candidate witnesses

**Status:** a new positive sufficient condition for the exact, arbitrary-finite-round
trace consistency problem, and a concrete sound constructor for a class of
candidate-output covers. This is not a new unconditional independence theorem.
No new credible standard complexity assumption implying the condition for
unrestricted PV1 proofs has been established.

The target is the original variable-code, variable-degree conventional
terminal-decision sentence D_old, via C1161/C1171's supplied-record open-matrix
interface Q(A,d,F,w,z). The record z includes genuine actual first-terminal
history and the original physical clock rectangle W, NOT a compressed or
substituted trace. We use the binary-magnitude interface only with the
C1171 reconstruction of the original length word from W, subject to its
stated object-calculus proof obligation.

## G1220.1 — covering future witness fibers is sufficient, even if they include
false assignments

Fix a putative winning finite-round KPT learner for negation of D_old, with r
fixed ordinary FP functions f_i(A,d,H), returning pairs (F,w) or finite encoded
batches of such pairs, where H is the preceding **actual full response history**.
The counterstrategy must provide a valid Q reply to every pair in every batch
on its path.

For a legal marked F, define the actual valid-prefix candidate fiber

  S(A,d,F) = {w : some i<=r and some valid prefix H of length i-1,
             (F,w) occurs in f_i(A,d,H), and Val(F,w)}.

Here ValidPrefix tests the same Q on every earlier generated batch; a repeated
raw key still means exactly the same deterministic native machine computation.
YES witness choices may vary, so all valid prefixes, not just a preferred one,
are covered. In the finite standard setting the prefix set is finite: each
possible first-terminal length is bounded by the original inclusive clock,
and the explicit record length is polynomial in that elapsed length, input
length, degree d, and code size. Fixed FP bounds on f_i therefore recursively
give finite length caps for each batch and record. These caps can be enormous;
no assumption that a syntactically short description gives a cheap enumeration
of those histories has been made.

Suppose there is a fixed uniform algorithm C(A,d,F) returning a finite union
of affine charts of candidate assignment words. Each chart is

  b_j + span_GF2(v_j1,...,v_jk_j)

with independent direction words and unambiguous encoding/decoding of
candidate assignments. Require S(A,d,F) ⊆ C(A,d,F), but **do not** require
C(A,d,F) ⊆ SAT(F). The latter is unnecessary because every chart point will be
individually checked by the exact original Val. In particular the cover does
not have to contain every satisfying assignment of F.

Choose d=2^m and compile a native machine A_d by C1209's fixed-template
self-specialization routine (the template reconstructs its exact own code).
On input F, generate C(A_d,d,F), enumerate all chart points, decode and check
each against Val(F,w). Return YES on the first valid witness and otherwise
return NO. Malformed guards follow the original convention. This is an
ordinary physical machine, not a teacher who fabricates or updates a trace.

Resource hypothesis: on marked keys needed for the learner interaction,
the actual compiled computation (including cover construction, chart
enumeration, original assignment validation, output and fixed self-code
reconstruction) fits (|F|+2)^d. One sufficient explicit bound, robust to
any fixed-degree physical compilation overhead, is that the logarithm
of the abstract runtime is o(d log_2(|F|+2)), uniformly for large d.
For example, charge construction T0(A,d,F) and all explicitly serialized
chart bits, plus

  poly(|F|+log d+chart description length) * sum_j 2^{k_j}.

The construction may choose a different fixed template for each learner;
its own code length is polynomial in log d, as in C1209. The cover guarantee
must apply to the actual A_d, not merely a rival or uncompiled code. It
suffices to make these guarantees for all suitable short codes (with the
same decoder/template), or prove them directly for the resulting A_d.
They need not hold for unrelated learners.

**Proof of finite consistency.** Induct over batches. The teacher generates
the actual first-terminal native record, with the literal old clock data,
and supplies the valid recovered assignment whenever A_d answered YES.
Hence YES cannot fail Q. For a NO at any stage (including a repeated earlier
key), the preceding prefix H is valid by induction. If the learner supplied
a valid witness w, then w is in S(A_d,d,F), thus in the enumerated cover,
contradiction to actual NO. This is equally true if an earlier NO is followed
by a candidate derived from a very long later native transcript. Each
batch therefore has a legal teacher reply. Induction contradicts a winning
learner; there is no need to reproduce a counterfactual trace or switch an
earlier answer. Nothing requires reconstructing the whole history from a
small label within the machine.

**Exact conditional consequence.** If every fixed finite KPT learner
extracted from a PV1 proof of neg D_old admits such a uniform cover/resource
bound for its self-specialized machine, then PV1 cannot prove neg D_old,
under the C1171 exact native/quantifier interface. Combined with standard
P≠NP and soundness, this gives independence of D_old in ordinary PV1.
The same implication holds via C1209's arbitrary finite trace-term scheme
if every finite scheme has the analogous cover for all its candidate terms:
after constructing A_d, all finite tests have actual standard records,
then compactness yields a trace-closed model of D_old. These are positive
conditional mechanisms, not hypotheses known to follow from PV witnessing.

Difference from C1161 and C1210: C1161 requires small descriptors for whole
history-dependent **batches**, including their keys. C1210's affine
preprocessing extension needs to cover all valid assignments of F. G1220.1
instead conditions on the supplied physical raw key and only covers witnesses
a particular learner could actually reveal. Arbitrarily wide formulas,
unbounded global history entropy and huge total output rank need not prevent
this route.

## G1220.2 — construct a sound fiber chart from Boolean DAGs

Input: Boolean circuit for one candidate pair, with history and unspecified
response bits as symbolic input; fixed code A and d or their symbolic
encoding constrained to their actual values. Use an injective, fixed-width
representation of raw F and w for each bounded circuit shape, including
active guard and exact key length/marker bits. Variable assignment lengths
can be separately indexed or represented with capped lengths and padding.
A valid assignment is necessarily within the original verifier's physical
cap for that key. Preserve all raw bits; do not identify logically equivalent
CNFs, because the actual deterministic code sees the raw key.

Represent each wire as affine form c + a·u over GF2:
* Inputs get independent coordinates and constants stay constants.
* XOR and NOT propagate exactly.
* AND with a constant, equal inputs, or complementary inputs simplifies.
* Every other AND output gets a new independent symbolic coordinate (shared
  by all its fanout). This DROPS a constraint; it does not presume the gate
  is linear.

For every genuine gate evaluation, extend the base input vector by assigning
each fresh coordinate its corresponding actual gate output. Then all
abstract wire forms give the actual wire values, by induction in topological
order. Thus the affine image is a sound outer approximation, even if the
learner circuit is completely nonlinear.

Fix the raw key by appending the linear equations for key/active bits. Row
reduce; an inconsistent system gives an empty fiber. Otherwise express
the solution as z0 + ker K. Project through the affine witness output map.
The resulting witness chart is exactly

  b(F) + span_GF2{ W v : v in a kernel basis of K }.

Row reduction of projected directions produces an independent basis.
Enumerating its 2^k points and checking the original Val is enough; never
enumerate free history bits or the kernel basis's original preimages.
Union over stages, batch slots, and length shapes yields a sound cover.

This works with arbitrary histories, including invalid ones; the resulting
extra assignments cannot produce a false YES since checked by Val. It also
means one can add any **sound derived linear restrictions** on valid
prefixes or any polynomially certifiable constraints actually respected by
their abstract representations to improve the chart. The weakest basic
method requires no trace-validity calculation at all.

Explicit DAG processing and row reduction take polynomial time in the
explicit circuit/bit dimensions, apart from enumeration of the projected
chart. The relevant geometric obstruction is consequently not whole-circuit
rank but **residual witness rank in the raw-key fiber**, plus the actual
cost of constructing that chart. Example: key x has N arbitrary history
bits, and witness map is Ax+Bz for z in GF2^k. Global affine output rank is
at least N; fixing key x leaves rank rank(B)≤k. Consequently all candidate
witnesses for the exact key are searchable in 2^k iterations, irrespective
of N. This is a representation genuinely omitted by the global-label test.

The included fiber.py constructs and computes such charts for explicit DAGs.
100 small random circuits were exhaustively checked over their input
assignments for sound coverage; a rank-67 global output map with 64 key
coordinates was verified to have residual fiber rank 3 and exactly eight
candidate witnesses. These are algorithm controls, not native KPT tests.

## G1220.3 — alternative exact support-tensor projection

For a fixed learner and key, its Boolean computation, valid-prefix native
Q verifiers, matching key and witness verifier can each be encoded as local
zero/one gate factors. Sum/contraction over all possible response bits and
internal gate wires in the Boolean semiring yields the indicator tensor of
S(A,d,F) above. This is an exact finite statement: each accepting assignment
to gate and record variables has the literal bounded prefix required by
definition; every such prefix extends to the deterministic gate values.
Similarly summing against literals on witness bits gives the exact support
projection oracle O(L): existence of a witness in S satisfying L.

One genuine advantage over full-history rank enumeration is that if the
support lies in an affine subspace of dimension k (possibly with 2^k
different points), only O(v(k+1)) such oracle queries of at most k+1
literals recover a valid witness, where v is the actual assignment width.
If O(empty) is false, this proves no candidate. Else maintain a nonempty
conditioned support, test each coordinate both ways using the oracle, and
choose a split on a varying coordinate if one exists. A split on a
nonconstant coordinate restricts the affine hull to a proper affine
hyperplane and decreases its dimension by at least one. At most k splits
leave a singleton. If all coordinates are already determined, output that
point. All queried prefixes are applied to the same exact support relation.
If instead a bound r on the number of distinct support points is known,
breadth-first splitting finds some singleton using O(vr) projections of
degree at most floor(log2 r)+1: the full binary splitting tree has r
leaves, so at least one leaf has depth <=floor(log2 r), and before finding it
at most 2r-1 nodes are inspected. This Boolean support method avoids enormous
integer moment weights counting histories; multiplicities are irrelevant.

Replace the chart enumeration in G1220.1 by this projected-support decoder.
If uniform exact tensor contractions of those low-degree projections fit
the physical resource bound, the same arbitrary-round counterstrategy works.
A sufficient ordinary contraction regime is an equivalent explicit factor
network of M=(|F|+2)^{o(d)} bounded-arity factors with uniformly available
elimination width o(d log(|F|+2)); the standard variable-elimination table
algorithm costs M·2^{O(width)}. This condition includes the factor-generation
cost and is NOT asserted for the naive full native clock-unrolled network.

## What remains / why this is not a settled main premise

The direct practical next obligation is to derive, for proof-generated
learners, a **uniform succinct raw-key witness-fiber cover** with the
required cost/rank tradeoff. It can be attempted with polynomial propagation
and projection on actual proof-extracted Boolean circuits. In particular
recognizing/projecting linear output relations is possible without knowing
the machine's future complete history; this is the positive new mechanism
that avoids the C1205 speculative-mask issue. It can fail if a learner takes
arbitrary future record bits as independent witness bits and the affine
outer approximation becomes the whole assignment cube. This does not itself
prove the true valid-prefix fiber is high rank. Tighten the chart using
actual trace and learner constraints, or prove a more efficient exact support
contraction.

There are two distinct gaps:
1. General FP learners and physical record caps can require enormous
   explicit circuit/tensor descriptions. Small factor rank or local gate
   arity alone does NOT bound generation time or contraction width. A
   finite tensor factorization of a huge truth table is not a feasible
   uniform construction.
2. Even if all individual actual histories are deterministic, this doesn't
   imply efficient reconstruction of their relevant bit values. Restricting
   to one canonical teacher witness history can make the history tensor
   rank one while still encoding arbitrarily expensive computation.
   Therefore **semantic rank alone is vacuous** as proof of the cost
   premise. Neither standard P≠NP nor one-wayness is known to imply the
   necessary uniform projection method. Do not claim B8 or ordinary-PV1
   independence follows from a generic low-rank hypothesis looked up in the
   literature.

No new repo/paper changes. Projection.lean compiles with Lean 4.26.0 and
proves basic support splitting / no-reversal-from-empty-sound-cover lemmas;
it is not full verification of the affine compiler, trace-closure theorem,
or object-PV interface. The proof is a concrete route to cycle work on the
true model-existence gap, not a lower bound for another unrelated circuit
class. No new credible independence theorem under a standard hardness
premise was obtained.
