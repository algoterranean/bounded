# R3397 — Canonical coherent raw prefixes without factoring teacher views

A source-specific strengthening of G3390 under the same nonconsensus
extra premise E=NE, not an independence theorem. Here no explicit
causal view factorization is required, and the image bound is on just
the next *raw formula* across all feasible witness histories sharing
the chosen literal raw prefix. Actual submitted challenges and
teacher assignment images may vary exponentially. This does not
recycle R3389's random-access obstruction. It retains the full earlier
physical skeletons and existentially retains correlated earlier
witness choices, never substitutes individually chosen views.

## Hypothesis and result

Fix an exterior finite r-stage ordinary FP Herbrand/KPT source W
for negative conventional signed D, with actual native code E, unary
degree d, and full actual previous Q replies. Stage i produces (F_i,w_i).
For a fixed actual code/degree and a finite prefix of raw keys B_1,…,B_{i-1}
with corresponding genuine signed first-terminal physical skeletons,
suppose all signs are ambient correct. For NO use fixed dummy separate
assignment. For YES allow **every genuine Val assignment** to that
key, including different assignments on different appearances of a
repeat. A feasible teacher prefix is a tuple of these assignments such
that filling the actual Q skeletons and applying original W yields
exactly the selected raw sequence B_1,…,B_{i-1}. The submitted challenges
w_j are reconstructed by W but do not restrict feasibility: a true NO
has no valid submitted witness, and a true YES has a separately selected
valid assignment. Work on the historical guarded domain; invalid outer
marked queries use the canonical trivial guard branch, while a legal
marked malformed raw formula is always negative.

Assume for every nonempty such feasible set in the construction below,
the set of possible NEXT RAW keys B across all feasible prefixes is
of polynomial cardinality in the total actual prefix/context size,
with one fixed exterior degree (plus code/degree lengths). The raw
key itself remains a genuine historical bitword; all other output
fields of W are unrestricted. One sufficient uniform source property
quantifies over every legal E,d and every ambient-correct feasible
prefix skeleton. This is not asserted for arbitrary PV proof terms.

**Theorem (external):** E=NE rules out a universally winning finite
source satisfying this condition. Full source W can inspect arbitrary
past witnesses and histories; no small image of submitted challenges,
separate teacher witnesses, or causal view labels is assumed. No
source-specific witness generation is computed by the solver.

## Exact succinct decision modes

Given a fixed compact generator of current selected raw prefix and
actual prior skeletons, unary log-work bound, binary d and a stage,
a nondeterministic E-time verifier can guess an entire feasible
teacher prefix: all prior genuine assignments (bounded by actual raw
width), then check every W-produced literal raw key against the
prefix using actual historical frames. The number of stages is fixed.
All data length and work at each previously established stage is
polynomial in d, hence exponential in the compact logarithmic budget.
For the candidate next raw key, run W on the resulting filled replies;
its submitted w output is ignored only when selecting the raw key.
Define NE modes asking whether k distinct such next raw labels exist,
and asking a specified length-bit or payload-bit of the first
length/lex-sorted label in a list of k distinct attainable labels.
Each guessed label has a full feasible witness-prefix certificate,
possibly different from the others. Binary k has compact logarithmic
length and at most exponential magnitude; verifying all labels and
distinctness is still exponential. This is a fixed uniform NE
language with a capped ordinary generator program, interpreter and
fixed polynomial checker slack, as in G3390. E=NE gives one fixed
deterministic E decider before selecting any actual self-code template.

Find exact image size M by binary search up to a proved exterior
polynomial bound. At k=M every sorted distinct list exhausts the
actual image, its least label is unique. Independently recover its
length and bits in polynomial time in d by the compact modes. Every
bit concerns the same actual label, not independently chosen
witnesses. The image nonempty by prior feasibility and totality of W.
Once this least label B_i is selected, at least one feasible earlier
witness tuple realizes it. Select **the entire filtered feasible set**,
not any particular earlier assignment. Determine ambient sign of B_i
by a compact NE SAT query using the selected-label generator; if
positive, at least one actual Val assignment exists to extend the
feasible set, although the machine does not compute it. On NO just
append dummy. Thus the next feasible-prefix set is nonempty.
At the finite end choose one full correlated tuple of teacher
assignments from the remaining feasible set externally. This one
tuple realizes every selected raw prefix, so all actual W challenges
(including arbitrary varying w_j) agree with the selected raw sequence.

## Self-reference and actual clock

Specialize a fixed ordinary code template to itself and d using the
same standard exact s-m-n compiler as ROOT3391/G3390. Embed the fixed
E decider and W source. Context(i) regenerates selected raw keys and
actual prior skeletons, not actual teacher witnesses. It uses the
previously described NE image predicates on **all** feasible assignments
to these prior skeletons. Sign(i) decides ambient SAT on selected
B_i by NE mode; then actual native evaluator E_d on input F searches
stages, computing Context(i) and comparing F= B_i literally. On first
match emit Sign(i), otherwise continue; default NO off the finite menu.
In order to compute skeleton of B_j for any j<i, simulate this very
same physical code on B_j; it matches at a stage ≤j and only uses
strictly earlier skeletons when regenerating that context. Repeats use
the first true sign, which is ambient truth of the same raw key.
Separate YES witness is external and independent of physical run.
The finite dependencies are acyclic. No compiler source is newly
emitted for arbitrary W, and this exact standard implementation
argument is not a bare-PV proof.

At fixed finite stages, initial code/degree reconstruction yields
poly(d) input. Given skeletons of polynomial length and computation
cost, all witness widths, W runtimes and possible raw label lengths
are polynomial in d. Compact queries have length O(log d), NE
decider has fixed exponential exponent, selected-label reconstruction
poly(d) by assumed image cardinal bound, and finite recomputation/
native compilation/trace and clock serialization add fixed polynomial
overheads. Induct stages, choosing sufficient fixed polynomial
watchdogs after the decider exponent, then take large d. All actual
first terminals on selected keys are timely since poly(d)≤2^d≤
(|F|+2)^d. Actual full physical packets, not shortened witnesses or
surrogate traces, are used. The final coherent external assignments
chosen above yield accepted Q at every stage, contradicting winning W.

This absorbs G3390 whenever its explicit view conditions imply
polynomial possible next RAW keys on each feasible prefix; not
necessarily all G3390 cases, because there can be exponentially many
possible earlier views and combined raw-key images. Conversely this
approach admits unrestricted witness/challenge variations and no
explicit factoring at all. No strict total relation between the
source classes is claimed. It removes a separate algorithmic
requirement for this local source property, not E=NE itself,
and does not establish that an actual proof of ¬D can always be so
normalized.

## Verified finite kernels and actual controls

RawPrefix3397.lean: four principal clean Std checks, 0 axiom-free,
no sorryAx. Nonempty raw-image choice narrows histories coherently;
successive prefix filtering preserves a single complete realization;
ambient-correct sign makes submitted challenge irrelevant to Q
polarity under the actual Val interfaces. These are finite logic
kernels, not a checked E=NE decider or native self-code compiler.

controls.py uses actual historical dense native code, real literal
Q packed trace/clock and Val. A short input (raw empty clause)
returns NO; longer tautological formulas YES. Stage2 raw formula
depends only on parity of the previous genuine assignment but
submitted challenge copies the full teacher assignment. Stage3
selects a short UNSAT raw formula iff first bits of both previous
assignments are 1. The canonical stage2 raw tag admits the lex-min
earlier witness with bit0, but that witness cannot attain the
canonical stage3 key; retaining correlated alternatives produces
a genuine complete successful chronology. All actual native fixture
teacher replies are checked, including actual NO with invalid
challenge. These are finite source controls, not an assertion that
all arbitrary source images are small, nor a new independence theorem.

Native stdout: six games, 252 checked first Q, 10,920 checked second Q,
2,730 checked third genuine NO Q, 24 raw labels across games,
10,920 coherent pair candidates. Whole actual native source table,
packed clock and first-terminal history are used in each control.
