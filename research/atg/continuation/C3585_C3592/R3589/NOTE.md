# R3589 — Actual normalized component teaching obstruction

## Main theorem (external mathematics)

This is a robustness strengthening of R3581's geometric
conditional finite-source result. The aim is to distinguish actual
hard positive witness selection from a large but trivial global
fiber caused by unused unary-name slots or disconnected products,
rather than add another arbitrary complexity premise.

Use the unchanged G3574 canonical deferred formulation of
original BinaryTDec in its intrinsic formed true-universal-open
theory UOpen:

    ∃ E,Dg ∀ F ∃ Z,a ∀ w   [B(E,Dg,F,Z,a) ∧ A(E,Dg,F,w,Z,a)].

The actual degree is d=|Dg|, physical marked first-terminal
record Z is not compressed, and a is the separate original
historical marked Val witness. B canonicalizes NO to zero
assignment, zero/unmarked guard to zero pair, and retains every
actual genuine YES witness when its unique physical Z is
given. The raw query key F stays EXACTLY the original literal
marked F throughout. We do not substitute a convenient
equisatisfiable smaller target in the source game.

Assume the recognizable but nonconsensus equality EXP=NEXP.
For each fixed exterior b≥1 set K=(ceil(log₂(d+2)))^b.
There is an actual native finite-source counterplayer family
E_{d,b} as in R3581, with stronger recovery for positive anchors.
Any hypothetical universally winning finite deferred source
must, for all sufficiently large d, reach a passing prefix and
an early first fresh true YES anchor F with the following
obstruction:

* deterministically normalize F by tautology/duplicate/subsumption
  deletion, unit and pure-literal choices, and zero unused slots
  when lifting. Keep the exact original width for the actual
  Val output;
* for **every** partial assignment to ≤K remaining active
  coordinates that admits an actual completion of the chosen
  normalization, simplify again and split residual clauses
  into actual incidence-connected variable components;
* some satisfiable residual component has minimum teaching
  dimension >K (hence >2^K genuine local assignments and
  VC dimension >sqrt(K/40)).

Moreover the source can be forced to lack even a successful
balanced recursive separator-decomposition tree with local
small teaching-mask leaves, as described in §4. The local
fiber may be much smaller than the full original reply fiber:
every recovered local witness is lifted and checked as the
**same original** Val assignment, but we do not claim that
pure-literal normalization preserves all original witnesses or
that original fiber cardinality equals the product after
canonical restrictions. It is an exact product only of the
restricted/zero-normalized actual subfiber. Large global VC
dimension alone from independent factors no longer defeats
this recovery method.

As in R3581, this is an arbitrary-finite-source NECESSARY
obstruction under the stated decision collapse; it excludes
sources satisfying the geometric recovery property but does
not prove unrestricted D nonproof. No consensus premise
implies the absence of these irreducible hard positive
fibers. PH noncollapse alone (even with ordinary OWF) does
not supply it. The actual conventional independence gap
remains. This is not a new SAT formalization or a generic
source projection claim.

## 1. Exact raw normalization and nonempty preservation

A legal ordinary historical raw CNF has literal clause
delimiters, signs, nonempty unary variable-index strokes and
end tokens. Its actual assignment width n is one plus the
maximum original zero-based name, or zero for empty
conjunction. The canonical marked witness has exactly n
assignment bits and the original assignment marker; malformed
formula has no actual Val. A syntactically closed empty clause
is unsatisfiable. Preserve n from the original raw parse,
BEFORE simplifying, including unused gaps and variable names
appearing only in subsequently removed tautological clauses.

Use the following fixed ordinary deterministic explicit
polynomial-time normalization, independent of the challenger.

1. Delete repeated literals in a clause, delete any clause
   containing both signs of one variable, and delete duplicate
   or strictly subsumed clauses. All preserve the conjunction
   exactly. When a smaller clause is true its larger
   supersets are true. Take fixed lex order for deterministic
   representation; preserve original names in this phase.
2. Apply an optional explicit partial assignment to selected
   active coordinates, with fixed bits. Remove a satisfied
   clause, remove a falsified assigned literal from other
   clauses. An empty residual clause signals no completion.
   This is exact truth equivalence conditional on the
   selected assignments.
3. Deterministically propagate unit literals (forced
   assignments), and whenever a pure literal remains choose
   its satisfying sign (fixed least-index order, units first).
   Each step removes that variable and repeats restricted
   simplification; at most n such meaningful choices.
   Subsumption/tautology/dedup may also repeat harmlessly.
   Pure literal choice is not forced in all satisfying
   assignments, but preserves nonemptiness: given ANY
   satisfying word of current residual, flipping that one
   variable to its pure literal's sign cannot falsify any
   remaining clause. Record the chosen values. This is an
   existentially selected subfiber, not a bijection of all
   original witnesses. Unit conflicts cause unsatisfiability.
4. On final lift set every unassigned coordinate not
   appearing in a residual clause to zero. It cannot affect
   residual Val; original clauses already removed are true
   by tautology, subsumption or the fixed partial assignment.
   Preserve their fixed values, original variable positions
   and exact original marked width n, even though the
   subproblems use much smaller dense names.

The initial normalization with no separator mask is run
before generating the mask roster. The theorem's later
quantification over masks refers to remaining active
coordinates AFTER these initial canonical choices.
For each such mask, normalize the restricted residual
again, preserving a completion conditional on the mask.
All purely unused bits are now fixed by the final zero
lift, not arbitrary free dimensions. We do not quantify
over masks conflicting with the canonical initial
assignment choices; every originally SAT F has at least
one completion of the initial choices, so at least the
empty mask is satisfiable at every positive anchor.

The ordinary polynomial-time work here is in the entire
physical raw F, not log of its length: parse, sort finite
literal lists, compare subsumption, apply restrictions and
record exact maps. That is affordable at the QP(d)
physical replay scale below. No external decision/SAT
oracle is used to select subsumption or pure choices.

## 2. Exact product of residual component fibers

On a residual without empty clause, build the variable
incidence components: variables are joined when sharing
a residual clause (equivalently connected components of
the variable-clause bipartite graph). Every residual
clause belongs wholly to one component. Each local formula
G_c is encoded in the historical raw grammar after
renaming its active variables densely in increasing
original-name order. Retain the injective map back to
original variable positions; local exact width is its
number of names, not original n. Dense renaming cannot
hide an exponentially long input; generating it from
the actual residual formula is ordinary polynomial-time
in explicit data.

For chosen normalization and separator assignments, write
S_c for the actual Val assignment bit set on local G_c.
Define a canonical original-width lift on the Cartesian
product ∏ S_c:
fill recorded fixed variables, insert each local witness
at its recorded original indices, put zero on all
remaining unused slots, append the actual original marker.
Distinct components have disjoint variable positions.
By agreement on the variables of each residual clause,
the original witness passes Val iff each local
component clause does. All already removed clauses
are true under the recorded normalization.

Therefore the actual original Val subfiber satisfying
those fixed assignments and prescribed zeros is in
bijection with ∏ S_c. If there are no residual
components, the product is the one empty tuple, yielding
the one canonical lifted witness. If any residual
component is unsatisfiable or empty clause present,
there is no completion. The factorization is a theorem
about the actual selected restriction and lift, NOT an
assertion the full unrestricted original fiber factors
after the deterministic pure choices. Each S_c embeds
in the original witness fiber whenever other components
are satisfiable: fix one genuine witness on every other
component and apply the exact lift. Hence VCdim(S_c)
also lower-bounds the original fiber VC dimension via
the coordinate inclusion. Fixed complete trace Z in
G3574 does not add shatterable coordinates.

These exact local Boolean identities are checked in
ComponentLift3589.lean: clause agreement, unused-slot
change, pure-literal preservation of satisfaction,
single-coordinate restriction equality, component lift
and its reverse under occurrence agreement, tautology,
all-unused-zero, and subsumption. This is a finite
Boolean/glue verification, not a new full archived
raw grammar or all-model PA proof. Actual native
controls independently exercise the original marked
Val and Q through concrete parsed reductions.

## 3. Compact all-mask component extraction

Suppose current actual source formula F is deterministically
generated from compact data in QP(d)=2^{polylog d} time.
Then its full explicit length and width n are QP(d).
Use the one fixed ordinary compact NE language as in
R3581/G3414. It interprets a deterministic compact
generator (with actual unary log-cap ℓ=polylog d) to
generate its query formula; modes test existence, two
distinct genuine verifying assignments under a short
partial mask, or existence with a specified bit.
Each mode is an actual NE predicate in the compact
descriptor because the generator cap and witness length
are paid, so a fixed EXP algorithm exists under
EXP=NEXP. No oracle calls in the actual solver.

Enumerate all partial assignments of size ≤K to
remaining active coordinates of original normalized F.
The count is ≤(K+1)(2(n+1))^K = QP(d); each mask has
polylog d binary data. For each mask, generate actual
simplified residual and its connected components in QP(d).
The compact generator of a component does NOT take a
huge component formula as uncharged compact data.
It reconstructs the original F from its fixed generator
recipe, performs the actual deterministic normalization
and restriction, builds the component list in fixed
order, then outputs component at selected binary index
and stops. The chosen separator mask, its component
index, and later short local mask are explicit
polylog(d)-length parts of that compact message.
External finite induction chooses a sufficient ℓ for
all its actual explicit work. No compressed advice
standing for an arbitrary actual F.

For each component use R3581's short teaching roster:
all coordinate masks of size ≤K, ask EXISTS and TWO,
find a singleton if present. On a chosen singleton
reconstruct bits independently by BIT queries with the
same mask and the same component recipe. If every
component yields actual local Val assignment, lift all
of them to the SAME original full-width marked Val
assignment and VERIFY it against original F. If any
component unsat or no short mask, try next separator.
A component's witness extraction and all masks/queries
cost QP(d), because there are at most n components,
each of width ≤n and every index fits polylog d.
Finite products of these QP costs remain QP(d). Empty
component list succeeds exactly with the recorded
width-correct lift. Can also test the all-zero or other
ordinary fixed paid witness programs first as R3581;
these do not weaken the necessity obstruction.

The algorithm thus succeeds if ANY separator mask
of size ≤K with a completion has every residual
component of best-case teaching dimension ≤K. This
includes K=0 *for the separator only*: arbitrary many
disconnected components with individually short
isolating masks are easy. Global teaching dimension or
global multiplicity could be large even when every
factor is trivial. If the algorithm fails on an
original SAT F, then every admissible mask having a
completion has a satisfiable component with no
isolating mask of length ≤K. Use R3581's elementary
minority-mask bound and the primary Hu–Wu–Li–Wang
COLT2017 [Theorem 6](https://proceedings.mlr.press/v65/hu17a.html):
TD_min(S_c)≤RTD(S_c)≤40 VCdim(S_c)^2 (positive
dimension; zero means singleton). The obstruction
forces |S_c|>2^K and VCdim(S_c)>sqrt(K/40). These are
local active residual witnesses, not just padding
variables. "Mask with a completion" is a mathematical
condition in the theorem; the solver uses exact
existence tests, not an externally assumed efficient
test for the whole condition.

## 4. Stronger balanced-recursive option, same compact cost

The direct solver can additionally search balanced
separator trees (no decomposition supplied by the
challenger). At each current normalized connected
component of active width n_C, first try local
teaching masks. If not recovered, enumerate all
separator assignments on ≤K active coordinates.
Normalize, split into residual components, try local
teaching masks on each. Recursively continue a child
only if it remains unrecovered and its active width
≤floor(n_C/2); otherwise reject that mask. Thus
unbalanced leaves are allowed if already locally
isolatable, and every successful one-cut recovery
is still included. Initial unconstrained
disconnected factorization is processed separately;
empty components succeed and unsat components fail.
A successful finite tree gives actual component
witnesses bottom-up, repeatedly lift using exact
recorded original names, verify local/full original
Val. No approximate identification of a witness.

The algorithm exhausts all such balanced recursive
trees in QP(d). At a recursive node the number of
masks is (K+1)(2(n+1))^K and at most n children are
considered for each. On an unresolved recursive
branch active variable count halves, depth
≤ceil(log₂(n+1)). The resulting crude search tree
bound

    [ poly(n+1)(2(n+1))^K ]^O(log(n+1))
      = 2^{O((K+1)(log(n+1))²)}

is QP(d), even fully backtracking all choices. Local
leaf mask checks and EXP decisions add only another
QP factor. A compact component generator can replay
its deterministic root-to-leaf path from original
generator recipe: O(log(n+1)) levels of separator
masks and binary component ordinals,
O((K+1)(log(n+1))²) descriptor bits, hence polylog d.
Recompute explicit restrictions, dense maps and
component ordinals, each size polynomial in original
raw formula; renaming doesn’t inflate names. The
whole generated formula is within one unary log-cap
of size polylog d. This is why recursive cuts do NOT
force explicit long prefix data into the compact
EXP decision oracle. No claim of efficient search
over arbitrary unbalanced depth n.

Consequently if this stronger solver fails on a
positive F, there is no such balanced decomposition
tree (with local isolating mask leaves) for this
fixed normalization and source scale. The
single-cut component entropy obstruction remains
valid because any successful one-cut tree would
already have been recovered. This encodes a real
algorithmic condition involving exact witness
fibers and primal connectivity, not a generic
assertion that every Boolean formula is
treewidth-bounded. Standard bounded-treewidth
SAT is independently tractable; prior
D2818/D2826/A3174/R2929 etc already give
structural SAT/source lower restrictions.
The new componentwise teaching criterion allows
large connected leaves with low VC rather than
demanding bounded treewidth of every residual.

## 5. Apply to every fixed finite source (conditional obstruction)

Use R3581's exact finite-source counterplay with
G3574's canonical deferred game and the above
componentwise recovery substituted for its original
large global mask roster. Fix a purported finite
winning W and exterior b. Actual E regenerates its
own literal native code and actual d-bit carrier;
on matching first raw F_i it computes TRUE SAT sign
by compact empty-mask existence and halts before
reconstructing a. To reconstruct that actual reply
for a later source query, run the actual SAME E on
F_i, which halts at its earliest match with strictly
earlier recursion dependencies, pack its complete
actual Z. If NO take a=0. If YES try the actual
normalized component/recursive-cut recovery and
provide the genuinely lifted original marked
a. Skip unmarked zero guard with canonical Z=a=0,
malformed marked raw gets true NO. Repeat raw F
reuses its exact same physical Z and chosen
canonical witness. On failed witness recovery the
actual off-match E may abort to default NO, giving
a genuine ordinary program; the diagnostic stops
at the first needed positive-recovery obstruction.
There is no fake current trace or altered formula
in the Herbrand game.

The physical generator and recursion details from
R3581 are unchanged: fixed program label,
compact self-specialization with actual dense code,
actual source terms W_i on full prior reply bytes,
all recovered QP in d by finite exterior induction.
Earlier actual computation/physical packing and the
new deterministic normalization and component
solver sizes are QP(d); so all later source terms
remain QP(d). The old genuine clipped clock of length
(d+1)(t+1)+1 is paid in full when reconstructed,
degree carrier d is explicit, actual t≤2^d≤(n+2)^d
for sufficiently large d. The actual formed
G3566/G3574 projection checks the same complete
receipt Z,a, not a compressed abstract product.

If no early recovery failure occurs, at the last
deferred anchor sign is exactly true and actual Z
available; no later anchor requires E to recreate
the last a, so external standard choice of a
genuine original Val witness suffices. Every
deferred challenge w, even after observing Z and a
of its own key, passes because YES true Val or
genuine UNSAT NO; guards pass. Thus a winning W
must cause the above obstruction at an EARLY
first fresh positive formula. At that anchor
actual sign YES and canonical fiber nonempty:
E has already halted with correct sign before
witness search for replay; the previous actual
prefix passed. G3574 shows the full positive
reply fiber really consists of one fixed trace
and all actual original Val assignments.
Our selected subfiber and local products concern
which of those legitimate a can be efficiently
regenerated. No artificial pruning of the
teacher's legitimate domain is claimed. Restricting
teacher to a subset for constructing a passing
interaction is permitted; defeating that subset
is not enough to win the original universal source.

This is complementary to the ROOT3591/next-loop
compact lex-max boundary: lexicography of the
full original witness fiber need NOT be preserved
through pure/unused normalization. We need only
one legitimate existential witness. Componentwise
known-count/unique-roster methods can substitute
for local mask recovery if their actual count
conditions are established, but no availability of
those counts is assumed or proved here. General
exponential search from decision collapse alone
is still unavailable, consistent with the
Impagliazzo–Tardos oracle separation in IKW §4.2.
Earlier G3414 adds deterministic isolation PRG
hardness to handle arbitrary compact witness sets;
R3581 gave the global teaching/VC obstruction.
No new arbitrary-source independence theorem
follows here.

## 6. Sharp limitation of syntactic normalization

There is no general theorem that these deterministic
simplifications force small teaching dimension or
a balanced short separator, even for *easy* SAT
formulas. For k independent triples (x_i,y_i,z_i)
impose equality chain x_i↔y_i↔z_i using the four
usual two-literal implications. For every pair of
triples i<j add the clause

    (¬x_i ∨ z_i ∨ ¬x_j ∨ z_j).

It is semantically redundant (each equality
triple entails its own ¬x_i∨z_i) but not tautological
and not literally subsumed by any chain clause
or other added clause. All variables occur with both
signs; no initial units. The actual witness set
is k independently equal triples, exactly 2^k
words and minimum teaching dimension k: to identify
one word must observe at least one coordinate in
every triple; one per triple suffices. Even if
ordinary subsumption is repeated, a partial assignment
to any one variable forces that entire triple
by unit propagation and deletes its incident
redundant clauses because one implication literal
is true. The other triples remain syntactically
connected via their cross clauses with no new
local subsumption, and independently selectable.
A mask of ≤K variables fixing s≤K triples leaves
k−s equal triples connected, teaching dimension
k−s. For k>2K every such restriction (if consistent)
leaves one residual component of >half active
width and teaching dimension >K. Hence neither
single-cut teaching nor balanced-recursive
recovery applies to this normalization. Nonetheless
all-zero is a genuine easy witness, so the
optional program menu recovers it at once.
The point is NOT actual hardness of this family
but inability to deduce a universal decomposition
from syntax/geometry alone. Detecting every
semantic redundant clause or general witness
simplification could itself require difficult SAT
reasoning. No premise of such a general
normalizer is smuggled into the actual source.

## 7. Verification and examples

ComponentLift3589: nine clean Std Lean principal axiom
prints, zero axiom-free, ordinary axioms only,
no sorryAx/errors/warnings. Actual Boolean
restriction, pure choice, unused zero, exact
agreement and product component conjunction,
tautology and subsumption checked. Full external
compact complexity and fixed proof-source
induction not formalized.

controls.py actual raw parser fixture, unit/pure/
subsumption normalization, separator masks,
component dense renaming and exact original
marked Val lift. 56 initial actual raw inputs,
87,216 real Val evaluations, 59 separator masks,
77 residual components, 487 exact product lifts,
31 normalized free slots. Each selected subfiber
checked by literal old raw Val against product
lifts and original witnesses respecting recorded
partial assignments/free-zero convention, while
nonempty preservation checked separately. Concrete
padding fixture width8 unused bits has 128
original witnesses and one canonical normalized
witness; disjoint XOR pair product global teaching
4 vs local1 even with tautological connecting
clause; connected center fixture global5 and one
cut gives four local1 components. Actual original
full Q checker 25 positive original-input receipts
(7,577 packed trace bits), with recovered witness
on unchanged literal original raw F, not on
component-only formula. Additional redundant
equality triple fixture confirms original teaching4
and all 24 one-bit cuts leave one width9 component
with teaching3, despite easy all-zero witness;
103,793 total actual historical Val evaluations
including this test. This is finite exact control,
not an arbitrary source compiler or global
compact EXP solver. Balanced recursive resource
bound is external mathematics, not an additional
native recursion implementation claimed in tests.

Replay pinned Lean4.26 + actual archived Python Q checker.
Source/log/replay SHA below. No commit/push/priority
claim or conventional ordinary independence result.
