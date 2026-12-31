# R3477 — Signed proof-information obstruction for actual finite negative sources

**Result and scope.** Every winning finite classical Herbrand source of the
kind in R3461/R3469 must (against one fixed ordinary signed solver)
reach a query with polynomially large **time-bounded conditional signed
certificate information**, measured in the exterior binary-numeric degree.
This permits enormous queries and receipts, and is broader than a particular
syntactic SAT class. It is a restriction on actual source DAGs, not a
normalization theorem for arbitrary proofs, and does not prove conventional
P vs NP independence, even under P≠NP. We also give an actual proof-producing
renamable-Horn and deletion-Horn algorithm, attaching the historical raw SAT
parser to the existing explicit native ER proof grammar. No universal
operator for a new target formula is assumed.

## 1. Actual signed certificate checker

For a legal marked historical raw formula F, a signed certificate is a
physical bit word either 1 followed by a marked full-width valuation w,
or 0 followed by a marked explicit native ER proof p. For positives use
the exact historical RawParser.verify F w. For negatives use histER:
the actual archived historical RawParser.parse F initializes a clause
DB with exactly its original clause occurrences, literals renamed from
zero-based to one-based names; NativeERSound2537.readProof, bounded,
run, and terminal empty-clause lookup are unchanged. This is the existing
native proof grammar with historical formula parsing, rather than an
assertion that the two independent old parser ASTs are definitionally equal.
Both checking algorithms are polynomial in the supplied raw words and
proof records (each reference and clause is explicitly paid; integer
fields in the native proof encoding are bounded by the input stream).
Malformed packets give no sign. Malformed F can be rejected separately
by parser; unmarked F is outside the matrix guard.

Signed3477.lean proves directly, for the actual checker:

* histER_unsat and histER_excludes_val: accepted native proof excludes
  every actual RawParser.verify valuation.
* semanticVerify_ER: exact historical semantic verification gives a
  satisfying assignment for the original one-based ER clause DB.
* sign_positive, sign_negative, sign_unique: accepted packets have their
  correct literal sign and cannot disagree on the same F.

The negative checker is complete externally: for each assignment to the
finite original variable range of an UNSAT CNF, some original clause is
false. Weaken that clause to the full assignment blocker; resolve all
2^w such blockers in the binary assignment tree, deriving the empty
clause. Explicit finite proof records realize every step. For SAT use
the actual marked full-width valuation. Thus some acceptable finite
packet exists for each legal F; no assumption that its length is
polynomial in F. Proof completeness here is a standard finite argument,
not a new all-model theorem about internally quantified ER.

## 2. Conditional physical program information and actual honest solver

Use the actual native two-work output/search-program format with search
parser and finite table, giving the unmarked raw body of F to the
program as input. Let

    κ(F) = min {|g| + ceil(log2(t+2)):
        g is a legal marked native search program;
        on raw F it reaches YES within t actual transitions
        and its output word passes the signed checker in §1}.

Here |g| is physical marked code length, not a state count, and t is
actual elapsed time, not a nominal exponent or padded trace cap. The
program is judged on this particular input F; it can use F as conditional
data. It does not have to be correct on all inputs, since its output is
independently verified. A finite literal printer establishes existence
of this minimum by §1, for SAT and UNSAT. The code need not be a printer:
small general programs computing certificates from F are permitted.
Set κ=0 for malformed F (the honest solver decides those using the
parser before certificate search).

Choose one fixed standard deterministic algorithm E_K. Parse F; for legal
F enumerate stages s=0,1,... . In stage s enumerate all bit words of
length≤s, test marked native program grammar, and for every legal
word simulate it on F for at most 2^s actual transitions. For a YES
terminal apply the independently signed checker to the emitted tape;
return the checker sign only if accepted. A program which merely claims
YES, emits an invalid or opposite packet, or terminates NO, cannot cause
an incorrect return. At stage s=κ(F) the witnessing g,t is in the roster
and within the cap. The full algorithm is therefore an ordinary total
correct SAT decision algorithm. Positive answer can retain the verified
full original valuation. There is no efficiency claim on arbitrary F.

A fixed ordinary universal interpreter performs each bounded simulation
in polynomial time in n+s+2^s, where n is the physical raw input length;
the emitted packet length is≤actual transitions. A fixed polynomial
checker pays the whole proof/valuation. At most 2^(s+1) words are tried
in each stage. Thus all stages through κ give

    elapsed T(F) ≤ C (n+2)^a 2^(c(κ(F)+1))

for fixed exterior constants. This survives a fixed ordinary
polynomial-overhead conversion to the historical five-work decision
machine format (all arithmetic and tapes are finite explicit data).
Neither the entire universal solver table nor this general conversion
is newly serialized or verified in arbitrary PA models here. The
external ordinary complexity estimate is sufficient for the standard
teacher obstruction below. Search3477.lean proves exact stage sign
soundness/completeness and consistency for the aggregator of actual
output words; Guard3477.lean includes the finite roster simulation
cost identity. Native controls execute actual legal candidate programs,
not the entire stage enumeration.

**Prior art and distinction.** Conditional time-bounded proof
information and the universal program search idea are established:
Krajíček, *Information in propositional proofs and algorithmic proof
search* (2021), https://arxiv.org/abs/2104.04711 and
https://www2.karlin.mff.cuni.cz/~krajicek/prfsearch.pdf, introduces
the minimum of conditional Kt over P-proofs. That is a closely related
proof-search measure and information-optimal search; its proof-system
comparison is not being reproved as novel. Our signed variant fixes the
actual physical native program format, attaches the actual historical
SAT/ER packet checker, includes positive valuations, and uses the
quantity for a finite actual Herbrand-source obstruction with physical
receipt accounting. Constants depend on the fixed checker and interpreter.

## 3. Exact source theorem, retaining long raw words

Use precisely the standard-equivalent signed supplied-checker D_chk
from R3461/R3469: exterior fixed E, binary-numeric positive degree d,
ordinary actual raw SAT F, existentially supplied genuine first-terminal
receipt fields and clipped clock, universal valuation challenge w
(on a negative sign), and positive Val checked on the supplied witness.
The actual clipped clock has length (d+1)(t+1)+1, not the entire
nominal (n+2)^d history. This is a statement about candidate sources for
the specified checker; no automatic equivalence in bare PV to the
intrinsic historical formula is needed or claimed.

Consider any alleged proof of the negative sentence in a universal
actual LPV theory to which the ordinary finite Herbrand theorem applies
as in R3461. After selecting E and d as constants and giving the supplied
fields coherent unary Skolem teachers, its actual finite candidate terms
and their nested teacher calls are expression DAGs, whose ordinary
segments are actual formed Code/Term. This source condition is essential.
Do not infer this shape for an arbitrary non-universal bounded-arithmetic
proof or any differently clocked sentence.

Fix E=E_K from §2. For each d the coherent teacher on every marked input
uses its actual deterministic run and exact first-terminal/clock
receipt and true witness or dummy, if timely; otherwise returns fixed
dummy fields. No feasible teacher runtime in d is assumed. All repeated
queries receive exactly the same fields. Every timely correct signed
candidate makes its local alleged failure false for every final w
challenge. Only calls in the *candidate* expression DAGs must be
controlled; arbitrary additional calls exclusively in final challenges
need not obey the information bound.

Let A be a common actual length budget in the R3461 two-tag calculus:
Short has physical binary length≤A and Long has log physical length≤A
(the previous kernel uses Nat.size.size; harmless constant slack).
Every actual formed term segment has a fixed polynomial output budget
in these input budgets, independent of notation recursion depth on
the paid word. Thus n≤2^A for *either* tag. If a reached marked F has
κ(F)≤K, the actual elapsed bound yields

    log2(T+2) ≤ C'(A+K+1).

If the right side is<d the run is timely even against the smallest
base (n+2)^d. Numeric elapsed/state/width/metadata fields are Short
with budget O(A+K+1), genuine packed physical trace and clipped clock
are Long with budget O(A+K+log(d+2)+1), because the physical full
trace length is polynomial in n,t and the fixed code. The positive
valuation is **Long** as well: width≤n but could be exponentially
large in A. No short-raw, short-valuation or random-access assumption
on F has been inserted. Raw malformed inputs have polynomial parser
bound; unmarked final candidates fail the guard outright.

**Theorem (external).** For any actual winning finite source as
specified, there exist fixed δ>0 and d0 such that for every ordinary
d≥d0, some reached query in its candidate DAGs or some final candidate
against E_K has κ(F)>floor(d^δ).

Proof: topologically order all finite term and teacher stages; let m
be their number, exterior constant. Enlarge one fixed integer C≥2 to
bound every actual term profile polynomial and the teacher bounds.
A0=O(log(d+2)+1), since E fixed and d binary. For any K and all prior
timely replies, choose a common budget satisfying

    A_(i+1) ≤ C (A_i+K+log(d+2)+1)^C.

Pick B≥2,C,A0,K+log(d+2)+1. Set e_0=1 and
e_(i+1)=1+C(e_i+1). Search3477 proves the exact finite bound
A_i≤B^(e_i), using B^(e+1)≥2B^e and C≤B. Choose δ>0 with
δ e_m<1/2 and K=floor(d^δ). As d→∞, B=O(d^δ) and A_i=o(d)
at every finite stage. Suppose all queries reached on the actual
coherent teacher have κ≤K. Induct: before interpreting each next
reply the term profile budget is established from earlier stages;
then log actual elapsed=o(d), so that next reply is indeed timely.
Thus the timely assumption is discharged sequentially, not assumed
on an inaccessible large query. All final candidates likewise have
actual timely correct signed replies; all alleged failure disjuncts
are false for every final valuation challenge, contradicting the
winning source. ∎

In particular a winning source cannot have only d^(o(1)) conditional
certificate information along these actual teacher paths. This is a
necessary condition, not a sufficient way to construct a winner.
The finite arithmetic recurrence and exact signed validators are
kernel-checked; the external Herbrand extraction and universal-machine
time analysis retain their stated premises. The actual formula
quantifier order, binary-numeric d and clipped physical accounting
are crucial. This argument says nothing by itself about conventional
D or its negation in arbitrary PV/S2/PA.

The same proof applies separately to any fixed polynomially checkable
complete sound Cook–Reckhow refutation system attached to the positive
Val checker, with fixed constants depending on the system. In that
version the hypothetical winner must defeat each fixed such teacher,
not one universal verifier for all correct systems. Neither P≠NP
nor NP≠coNP establishes that every actual winning source has low
information on its reached paths. Conversely a short proof *exists*
without a short fast conditional producer; polynomial proof length
does not imply O(log n) conditional program information. This is the
reason proof-length assumptions alone do not complete this route.

## 4. Actual broader structural class, proof-producing algorithm

producer.py implements the following signed producer, preserving old
clause DB indices and original signed literal names. R3469's
positive-conflict cover search finds the minimum deletion-Horn set B.
For each assignment σ:B→{0,1}, remove satisfied clauses and the false
B literals from all other clauses. Let Dσ be the clause of exactly
the B literals falsified by σ. For each surviving original occurrence
C its old literals lie in Dσ∪C_res; weaken its actual old DB index
to that clause. Ordinary forward Horn propagation now derives
Dσ∨x whenever residual head x is newly forced: resolve on each
triggering body literal with the previous guarded forcing unit.
An empty-head triggered residual gives the actual blocker Dσ.
If some branch is SAT, lift the merged full-width valuation and
check actual original raw Val. Otherwise resolve opposite branch
blockers in the full assignment tree to derive empty. Guard3477
kernel-checks exact native resolve membership for guarded
clauses, elimination of a guarded unit, merging opposite blockers,
and original-to-guarded-residual weakening.

There are≤2^k branches for k=|B|, each with polynomially many Horn
rule scans, forced additions and actual proof records; proof index
and literal widths are paid polynomially in n,2^k. This gives a fixed
standard conditional certificate-producing program with
κ(F)=O(log(n+2)+k), not merely efficient sign prediction. In a
winning source the theorem thus excludes every sufficiently small
such signed-certificate profile (no small-n assumption except
what the actual term bound gives).

The producer first tries **renamable Horn**, a larger syntactic
class. An orientation r_i specifies the original truth value when
the renamed variable i is true. For every pair of distinct names
represented in one clause by literals a,b, forbid both having
orientations matching their original sign. This is ordinary 2-SAT
on orientations: edges a→¬b and b→¬a, each literal represented in
the orientation implication graph. SCCs give satisfiability iff
no variable equals its negation component, and topological order
constructs the orientation. Duplicate original signed literals
are deduplicated inside clauses, not across original clause DB
occurrences; tautological opposite-sign pairs on one name do not
need a constraint. With a successful orientation apply the same
Horn guarded-unit proof in **original signed literal names**, even
when the renamed positive head is an original negative literal.
Thus no semantically equivalent replacement CNF is silently used.
This polynomial-time classical algorithm supplies either actual
Val or an explicit actual native ER proof in polynomial physical
time. Its fixed conditional signed program has κ(F)=O(log(n+2)).
This is not a novelty claim for renamable-Horn recognition.

Strict scope improvement over deletion-Horn parameter: for t leaves
use disjoint clauses (x_i∨y_i∨¬z_i), negative observations ¬x_i,¬y_i,
and a binary tree of dual-Horn clauses (z_a∨z_b∨¬z_parent). An
optional positive root unit makes the formula UNSAT. Every
deletion-Horn cover must hit each disjoint positive pair {x_i,y_i},
so k≥t. Simultaneously flipping all names gives Horn; the explicit
compiler gives small signed certificates in both cases. In unary-name
raw grammar n=poly(t), so signed information is logarithmic
while deletion-Horn parameter is polynomially large. This shows
strictly broader recognized input families and does not claim the
existence of a winning source with these fixtures.

## 5. Auditable scope and replay

Pinned Lean 4.26.0, historical PaperII archive and existing
NativeERSound2537. Replay from repository root:

    bash research/atg/continuation/C3473_C3480/R3477/replay.sh Signed3477 Guard3477 Search3477 Controls3477
    python research/atg/continuation/C3473_C3480/R3477/controls.py
    python research/atg/continuation/C3473_C3480/R3477/native_search_controls.py

Regenerate Python samples before Lean Controls3477 if missing.
16 new named Lean audit reports: Signed6, Guard5, Search5, all
ordinary axioms, no sorryAx. Historical NativeERSound dependency
reports 7 previous checks, excluded. Controls3477 actual historical
parser/ER evaluation accepts raw length13237 and proof length4155,
rejects marked truncation, accepts positive empty CNF. The Python
producer checks 600 raw cases (230 positive,370 negative;788 actual
ER records,24700 packet bits) and 12 larger renamable-Horn controls
(936 actual ER records,38310 packet bits; deletion-Horn lower64).
Independent historical Val and native ER-checker acceptance are
used, with truncation/source-change rejection. Native search
controls execute six actual native printer cases, each with six
candidate variants and four physical caps, 144 trials, 12 accepted
signs, 1482 elapsed transitions. The full universal enumeration
and all-time machine compilation remain external, as stated in §2.

No proof-source normalization, arbitrary proof-system simulation,
full serialized E_K, PA internal totality or broad independence
is claimed. The useful remaining gap is to infer low conditional
certificate information for all reached candidate DAGs from some
real proof-theoretic resource, or to show impossibility under a
credible standard assumption; ordinary P≠NP alone presently does
not do that.
