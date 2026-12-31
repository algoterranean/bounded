# R3485 — Proof-width obstruction on the actual lexicographic SAT path

**Result.** A fixed ordinary signed decision algorithm can exploit
small tree-like Resolution proof **existence**, without being given
proofs or assuming an efficient proof producer, on just the false
zero-children of the lexicographically first satisfying assignment.
For the finite classical Herbrand source presentation of R3461/R3477,
every winning source must reach a candidate violating this structural
profile. We give actual native ER/Val controls and exact kernel
sublemmas. No arbitrary Herbrand-source normalization or direct
conventional P vs NP independence follows.

## 1. Exact signed path parameter

For a legal marked historical raw CNF F of physical body length n,
use the dense variable order 1,...,V (V≤n because names are unary).
For assignment prefix p let F|p be the literal residual: delete
satisfied clauses and delete false assigned literals from all other
clauses, preserving original unassigned variable names. Occurrences
remain distinct, while duplicate identical literals inside each
clause are normalized as a set. The representation is actual old
raw CNF when serialized, not an alternative NP encoding.

Let W(G) be the minimum width of a non-tautological Resolution
refutation from actual clauses of an UNSAT residual G, using only
initial clauses that occur in the derivation. Normalize clauses by
set equality. At full width V, ordinary Resolution completeness
gives a finite derivation; width0 is allowed when an original empty
clause exists. No weakening needed in the definition. If F is
UNSAT, set L(F)=W(F). If F is SAT, let a be its lexicographically
first dense satisfying assignment, 0 preferred. Define

    L(F)=max({0} ∪ { W(F | (a[<i]·0)) : a[i]=1 }).

All the listed residuals are UNSAT precisely by lex-first choice.
No obligation on unrelated prefixes or on the true branch. This
parameter is semantic; the algorithm need not know a or L(F).
Malformed inputs are handled separately by the actual parser.

## 2. One fixed deterministic proof-producing algorithm

For each width bound w enumerate closure under Resolution of the
non-tautological input clauses of length≤w, adding only new
non-tautological resolvents with length≤w. Keep an actual original
clause occurrence index for each initial representative and emit
a native Resolution record for each new representative. Each
unordered pair needs consideration once because the sign of its
pivot can be either polarity. For taut-free clauses a self-pair
cannot have complementary pivots. All input occurrences remain
in the actual proof DB, including unused wide clauses. If an empty
clause appears, return its actual proof record index. Otherwise
report only "not refuted at this width", never claim SAT from that.

The width_refute implementation in width.py uses exactly this
procedure. The total finite number of representatives is at most
sum_{j≤w} binomial(2V,j)≤(2V+1)^w for w≥0 (use padded
ordered encodings of length w). All pair processing, literal
scans, source-codec and proof serialization are polynomial in
the input length and this count. Induction on a width-w proof
shows that exhausted saturation contains every derivable
width-w clause modulo set equality. Standard completeness at
w=V follows from Resolution completeness; alternatively eliminate
variables by Davis-Putnam (pivot resolvents), dropping tautologies,
whose non-taut set clauses have length≤V. Lean proves the generic
literal derivation closure and detection of an empty representative
using the native same/resolve. Finite saturation of the Python
implementation is an external direct argument, not a checked
equation of that Python loop and Lean.

Stage w first runs this closure on F. If refuted return actual
checked native ER packet tagged NO. Otherwise construct a full
candidate valuation: obtain p=empty, and at each i run width-w
closure on F|(p·0). Append 1 if this residual is refuted by the
actual checker; append 0 otherwise. At the end return YES only if
the independent original RawParser.verify succeeds. If it fails,
advance w and retry from scratch. No residual refutation is
asserted just because the search ended; in the Python control
every emitted residual refutation is actually checked against
that literal residual's marked encoding.

**Exact successful-stage characterization (external).**
For UNSAT F the stage returns NO iff w≥L(F), and can never return
YES. For SAT F the stage returns YES iff w≥L(F), and the output
is then exactly a. Indeed, by induction along a, when a[i]=0
there is a true satisfying completion, so soundness prevents a
false refutation. When a[i]=1 the definition of L and saturation
completeness ensure the failed zero-child refutation. Thus w≥L
suffices. Conversely any successful greedy full valuation is
lex-first: if a strictly earlier satisfying assignment existed,
at the first differing position the algorithm chose 1 although
an actual satisfying completion with 0 existed. This contradicts
the sound certificate of the zero-child used to choose 1.
Every 1 along this successful path therefore has some width-w
refutation, proving w≥L. If the stage has chosen a wrong 0
because a zero-child UNSAT was not yet refuted, no other sign
is returned by that valuation; the final independent check fails.

Therefore increasing w=0,1,...,V produces a total correct signed
algorithm on all legal standard F with time bound

    T(F) ≤ (n+2)^{C(L(F)+1)}

for fixed exterior C. At most V+1 closures per stage, width
capped by V, explicit residual raw length≤n+1, polynomial
native record overhead. Positive final full-width Val and
negative original occurrence ER are literal signed certificates
of R3477. Fixed native polynomial-overhead compilation and
retaining successful output imply κ(F)≤C'(L(F)+1)log₂(n+2).
Neither complete decision-machine serialization nor model-level
time induction is newly claimed. The actual code tested is
standard Python proof producer/validator; the ordinary complexity
estimate and historical native conversion are external.

Prior art: Ben-Sasson–Wigderson, *Short Proofs Are Narrow —
Resolution Made Simple*, JACM 48 (2001), §8 describes minimum
width search, https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf.
The standard bounded-width saturation method is emphatically
not claimed new. Our application is the signed lexicographic
path parameter with actual raw/ER validation, and the quantitative
necessary condition for actual finite negative sources below.

## 3. Finite actual source theorem: structural proof existence, not merely Kt

Use the exact standard-equivalent supplied signed checker D_chk
and finite classical Herbrand source extraction of R3461.
Freeze arbitrary E,d before introducing fresh unary teacher fields
h(F). Candidate DAGs have actual formed LPV segments, arbitrary
teacher calls between them and final challenges w. Specialize E
to the fixed algorithm in §2, compiled externally in the ordinary
historical decision format. The coherent teacher sends its actual
correct first-terminal and clipped clock (or dummy on a miss),
with actual positive valuation. Repeated F receive identical
fields. If timely, a reply defeats every final w; calls confined
to final w need not be controlled.

Let A be the common R3461 two-tag physical length budget
(Short |x|≤A or Long ||x||≤A), so raw n≤2^A. By §2,

    log₂ T(F) ≤ C'' (L(F)+1)(A+1).

Actual numeric fields accordingly have Short budget
O((L+1)(A+1)+1); actual physical traces and clipped clock of
length (d+1)(t+1)+1 have Long budget
O((L+1)(A+1)+log₂(d+2)+1). Positive Val is Long
(since V≤n may be exponential in A). Both raw input and physical
reply can be very large. Other actual formed term segments have
fixed polynomial budgets by R3461's actual syntax compiler.

For each fixed finite winning source there exist δ>0,d0 such
that every standard d≥d0 reaches some candidate-DAG query or
final candidate with L(F)>floor(d^δ). Indeed if along this
actual coherent teacher every reached L≤K, absorb products into
a fixed polynomial A_(i+1)≤C(A_i+K+log(d+2)+1)^C. The exact
finite recurrence from R3477 bounds it by B^e_i with e_i fixed,
B=O(K+log d). Choose K=floor(d^δ) with δe_m<1/2 at the fixed
maximal source depth m. Inductively log elapsed=o(d), so each
next reply is actually timely even for n=0. This verifies the
timeliness premise before processing that reply, not by assuming
its output length speculatively. All alleged failure disjuncts
are then false, contradiction.

**Stronger size-relative consequence.** For every fixed exponent
k and constant c, at every sufficiently large d a winning source
must reach some F with

    L(F) > c(log₂(n+2)+1)^k.

If not, the teacher budget update is polynomial in A_i+log d
itself, with a fixed polynomial for the entire finite source;
starting from A0=O(log d+1), all budgets remain polylog d.
Hence all replies are timely by the same induction. This
rules out even quasipolynomial actual proof-producing SAT time
on the reached sources, without requiring bounded physical
query lengths, structural tags, or a supplied proof menu.

We can now infer this obstruction from **existence of small
ordinary tree-like refutations** on exactly the relevant
negative residuals, without any producer assumption. In the
Ben-Sasson–Wigderson Theorem 3.3, width of refutation is at most
initial clause width plus log₂(minimum tree-like refutation size)
(up to rounding). Even though the paper permits weakening,
the resulting refutation can be normalized to the pure
non-tautological set Resolution grammar used here without
increasing width: maintain a derived subclause for every
non-tautological line, skip weakening, and at a Resolution
node either a selected parent subclause misses its pivot and
already subsumes the resolvent, or resolve the selected
subclauses. If a parent is tautological, a non-tautological
resolvent can arise only by deleting one literal of its
complementary pair; the other parent then subsumes the
resolvent. Original tautological premises can be discarded.
Empty derivation stays empty. This is ordinary finite proof
normalization, not normalization of an arbitrary arithmetic
proof source.

Consequently, suppose the reached marked queries have initial
clause width bounded by c(log(n+2)+1)^k, and every relevant
UNSAT residual (F itself on NO, or each zero-child at a 1 of
the lex-first assignment on YES) has a tree-like refutation
with log-size ≤c(log(n+2)+1)^k, for fixed constants c,k.
Residual initial width only decreases. Then the same profile
bound contradicts a winning source. In particular if all
reached formulas have bounded initial clause width, a winner
must, for every fixed k,c and every sufficiently large d,
reach at least one relevant actual negative residual whose
tree-like proof size exceeds 2^{c(log(n+2)+1)^k}, after
adjusting the constants in the width threshold. This is a
proof-complexity constraint on a real source, not a lower
bound for EF, not a claim all reached queries are hard, and
does not imply those residuals were themselves direct
Herbrand queries. General DAG-Resolution size alone is not
enough: BSW's general size-width bound also depends on V,
which can be exponentially large at the actual physical
teacher budget.

There is no known inference from P≠NP alone that bounds
these reached residual proof widths or supplies tree-like
refutations of this size. With P≠NP, ¬D is true in the
standard equivalent presentation, but that does not exclude
a proof of it. Earlier D2794 (E=NE controls negative
branches, but lacks general positive witness extraction)
and G3414 (EXP=NEXP plus nonadaptive NP-search under
nondeterministic circuit hardness) already give stronger
nonconsensus conditional routes. The present result does
not quietly reintroduce either as a credible premise.
Nor is bare-PV equivalence to the intrinsic historical D
or unrestricted S₂¹ witnessing inferred.

## 4. Strict examples and limitations

For t disjoint triples impose odd parity x⊕y⊕z=1 by its
four actual width3 clauses. Each triple has a positive
conflict triangle, so deletion-Horn needs≥2t variables.
It is not renamable Horn: upon flipping variables the
forbidden-pattern parity may change, but four distinct
forbidden assignments remain, with a corresponding
clause of at least two positive literals (for one parity
the all-positive clause; for the other three two-positive
clauses). Yet lex-first uses (0,0,1) on each triple; each
failed zero-child has an actual empty residual clause, so
L(F)=0. Add the four opposite-parity clauses on the last
triple: UNSAT, with exact width3 refutation from the eight
actual clauses. There are no initial width<3 clauses, so
a narrower refutation is impossible. As raw n=poly(t),
this extends the earlier structural criteria genuinely,
although disjoint triples are not claimed hard for
general algorithms. For a stronger connected example, add every
positive binary clause (z_i∨z_j), i<j. The original lex-first
assignment still satisfies the new clauses, so it stays lex-first;
its failed zero-children still contain the actual empty clause.
The primal graph contains K_t on the z variables and the incidence
graph contains a subdivision of K_t using these binary-clause
vertices (hence treewidth at least t−1 in both cases). On adding
the opposite parity to the last triple, the width3 refutation
still works. At width≤2 the only nonempty starting clauses are
positive binary clauses, which admit no pivots, so the width3
minimum remains exact. Thus even low incidence/primal width
is not required for this profile; no stronger graph lower bound
or algorithmic hardness of the fixtures is asserted.

A separate actual control (1∨a∨b) for all signs of a,b
forces first variable 1. At width0 the algorithm incorrectly
tries zero but refuses its failed valuation. Width2 certifies
the residual and produces the actual correct witness. Thus
the unresolved stage does not itself act as an untrusted
teacher NO. For arbitrary SAT formulas there can be very
large minimum width on a skipped false branch even though
some later satisfying witness is trivial (e.g. put a
hard UNSAT under the zero branch of a selector). Low
signed Kt information is strictly more permissive than
this width criterion; the profile is sufficient, not
necessary for general fast signed solving.

## 5. Replay and exact kernel scope

Pinned Lean4.26.0 and historical PaperII. Replay from repo root:

    python research/atg/continuation/C3481_C3488/R3485/controls.py
    bash research/atg/continuation/C3481_C3488/R3485/replay.sh Width3485 Lex3485 Controls3485

Native dependencies freshly built in temp: NativeERSound2537,
Signed3477 and Backdoor3469 (their audits are not new).
Width3485 checks literal native narrow derivation completeness
under closure, empty representative detection, historical
residual satisfaction from matching original prefix, exclusion
by actual historical signed checker, exact soundness of an
optional residual refutation, and actual greedy walk under
local coverage with only witnesses for 0 and proofs for 1.
Lex3485 adds exact path recovery and excludes an earlier
satisfying completion at every chosen 1, by the actual checker.
The exact walk does not assume a complete SAT oracle.
Python saturation, BSW adaptation, external time/profile
recurrence and Herbrand extraction are separately stated
mathematical arguments. Native controls use actual old
Val and ER grammar, marked source/proof bit streams and
negative tamper tests. No arbitrary-model bounded-width
machine theorem is asserted.

**Final receipts.** 13 new named Lean audit reports (Width9,
Lex4; one axiom-free), ordinary axioms only, no sorryAx.
Controls3485 evaluates the actual historical sign checker on
raw5293 / ER1257 bits, rejects truncated proof and checks
positive empty CNF. Python tests 220 random actual formulas
(91 positive,129 negative;236 width stages,23 resolution pair
attempts,21 new records,68 proved prefix flips), 8 odd-parity
fixtures, 6 connected clique-minor fixtures, and the explicit
failed narrow-stage example. All controls passed. Sample bits
are included as actual byte-per-bit inputs to Lean. Replay
builds dependencies sequentially with -j1. No public push.
