# R2841 — a proof-supplied rank-one envelope can be extracted from literal resolution

No BRCP, variants, paid markers, hull or alternate target. This is an
actual proof-source compiler and a sharp obstruction to replacing
proof-source conditions by a generic efficient certificate generator.
It combines R2833's isolated rank-one OWF instances with R2825's
projected source compiler and R2817's honest stage replay. No
unrestricted PNP independence, no arbitrary PV normalization.

## 1. Exact projection-uniqueness certificate

Let A(x,z) be an actual raw CNF, where z is a fixed list of k
distinguished Boolean coordinates (projection). Other variables x
include arbitrary source inputs, gate variables and auxiliary
witnesses; they need not be unique. Externally fix all known first
context, short summaries and stage metadata. Encode a compact
explicit Boolean source DAG by its literal Tseitin gate clauses, add
a clause requiring the source's output to be valid, and designate
the projected backdoor bits. These are standard paid finite objects
with actual unary variable-name costs.

Construct a second copy A(x',z') with disjoint variable names.
For every j<k and b in {0,1}, allocate fresh selector s_{j,b}.
Add one clause OR_{j,b} s_{j,b}, and clauses
    ¬s_{j,b} ∨ (z_j=b)
    ¬s_{j,b} ∨ (z'_j=1-b).
No one-hot requirement is needed. Call this literal CNF U_A.
(For k=0 the backdoor is empty and no proof is required.)
An assignment satisfies U_A iff there are two satisfying A
assignments with differing distinguished projections. Thus UNSAT
of U_A asserts uniqueness of the projection even if A is UNSAT,
not existence, and does not assert full unique witness.

**Theorem.** A checked explicit ordinary resolution DAG refutation
of U_A allows extraction of one k-bit vector v in polynomial time
in actual A and proof size, such that EVERY satisfying A assignment
has projection v. No SAT queries, rank computation, or assignment
oracle. If A is UNSAT we may output an arbitrary v. Under the
presence of a valid projected output, v is its exact value. The
result remains true with arbitrary original input/witness
nonuniqueness. All physical formulas and variable IDs are ordinary
historical marked raw CNFs, not idealized free labels.

Proof: for each j restrict the selectors so that s_{j,0}=1 and all
others 0. Restriction yields precisely
    [A(x,z) ∧ z_j=0] ∧ [A(x',z') ∧ z'_j=1]
on disjoint variable sets. The restricted resolution proof is
computed by scanning its original DAG in order. If the restriction
satisfies a line, discard it. Otherwise retain a derived SUBCLAUSE
of its restricted original clause. An unsatisfied restricted
axiom is retained exactly. Suppose original resolution step
C=(L\{p})∪(R\{¬p}) remains unsatisfied:
- If pivot is fixed, the parent with the FALSIFIED pivot literal
  cannot be satisfied elsewhere (that literal would occur in C),
  and its retained subclause lies in restricted C. Reuse it.
- If pivot is unfixed both parents remain unsatisfied. Reuse one
  retained parent if it lacks its designated pivot literal;
  otherwise resolve the two retained subclauses. The resulting
  clause is a subclause of restricted C.
The final empty clause is retained. No new clause is larger than
its corresponding restricted original; ≤ one line per original
line, no weakening rule required, tautological lines harmless.
The proof remains a DAG with original sharing.

In a literal resolution DAG over the disjoint union, label each
axiom by its side (if an empty axiom occurs, select its actual
provenance side). Every resolution inference uses a complementary
pivot occurring in both premises. By disjointness its premises
have the SAME provenance side; its conclusion inherits that side,
including the empty clause. Hence the final empty's ancestor DAG
is a refutation of just one side. Choose v_j opposite the bit
asserted by that side. If A has a satisfying assignment, all its
projections must have v_j, by soundness of resolution. Do this for
k bits; total polynomial in literal proof/formula sizes, retaining
all parent indices and content. No arbitrary disjunction or
interpolation assumption. This is an elementary literal form of
resolution feasible disjunction, not novel general interpolation.

For a **rank-one zero-gated Boolean image** from R2833, the
distinguished projections include a forced flag=1 (or designate
full witness). On the valid branch all vectors have this flag.
If image is contained in one line through zero over ANY F_p,
the flag normalizes the one scalar, so all valid vectors equal.
Thus A for the valid branch has the uniqueness property; one
actual proof of U_A extracts the line direction, not merely a
rank number. For general rank without this special normalization
the uniqueness formula may be SAT and theorem does not apply.

## 2. Proof-derived first-repeat normalization

In R2825's actual essential-repeat framework, at a first literal
F,w occurrence let B be canonical Horn backdoor as before. For
each hypothetical future repeated-witness term, form a compact
first-context Tseitin A containing its projected B outputs and
validity check. One can also Horn-complete the projected output
inside A and test actual RawParser.verify, outsourcing no
SAT oracle; Horn is deterministic FP.
If the term can emit a valid repeat projection, and a supplied
literal ordinary-resolution uniqueness refutation U_A is
available from that first context, the above algorithm yields
the B projection whenever valid. Horn-complete the extracted B
and run actual RawParser.verify on the actual original F.
For empty A, the choice is harmless (ordinary final verify).
One such proof per finite candidate/summary/metadata
possibility gives an actual menu; costs polynomial in physical
first-context A and proof sizes for each. If these sizes and
their generation are bounded by first-context polynomial and
the finite summary charge satisfies R2817's existing staged
inequality, ordinary D KPT source is defeated by same first
match replay. This uses arbitrary nonlinear gate DAGs, not
R2825's affine gates. It is a concrete proof-bearing sufficient
source criterion, not a theorem that arbitrary sources satisfy
it; neither rank number nor mere existence of short proofs
suffices. No claim that a minimal winning source supplies such
resolution certificates.

## 3. Under ordinary OWFs, no generic uniform producer even for isolated rank-one instances

Use R2833's standard OWF f and random affine hash isolation:
given y=f(X) choose k uniformly from 1..n+1 and random affine
hash h to k bits. Some k has mean survivor count μ∈[1/4,1/2];
pairwise independent indicators imply exactly one preimage
survives with probability at least 3/(16(n+1)) overall.
Build literal raw Tseitin F encoding f(x)=y and h(x)=0,
forced flag and optional even-width dummy, tautological
all-positive clause as R2833. Its full satisfying gate assignment
is unique on that event. Form U_F comparing all full witness
bits (or original seed bits). Build any alleged FP/PPT producer
that on these promised isolated instances supplies checked
polynomial-size literal resolution refutation (with inverse-
polynomial probability if PPT). Verify its output, apply
the extraction theorem and verify recovered assignment in
original raw F before extracting the seed. Off promise discard
invalid proof or invalid witness; no false inversion. Polynomial
time overall, inverse-polynomial inversion probability on
uniform y, contradicting ordinary OWF security. This rules out
uniform certificate GENERATION as a generic replacement for
proof-bearing normalization. It does not rule out existence of
short refutations, perhaps containing the hidden seed, or
a source-specific proof certificate already supplied by the
bounded-arithmetic proof. This holds for the very same actual
rank-one images as R2833; no injective OWF or exponential
security premise. Hash isolation prior:
[Valiant–Vazirani, TCS 1986](https://doi.org/10.1016/0304-3975(86)90135-0).

## 4. EF scope and prior art

The side-provenance argument is specific to resolution. An EF
extension can mention variables from both sides and prevent
the simple lineage split. If an accepted proof system admits
polynomial-time WEAK feasible disjunction (identify true
disjunct, not produce its proof) and polynomial-time selector
restriction into separate branches, the same argument transfers.
No such property asserted for arbitrary EF, even for this
specific uniqueness family. The full general problem is
closely related to feasible interpolation/disjunction. See
[Krajíček–Pudlák, Some consequences of cryptographical conjectures
for S₂¹ and EF (1998)](https://www.sciencedirect.com/science/article/pii/S0890540197926742):
RSA security obstructs feasible interpolation of EF; this
is not identical to the fixed-y disjoint specialization here.
[TFNP Intersections Through the Lens of Feasible Disjunction,
ITCS 2024](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.63/LIPIcs.ITCS.2024.63.pdf)
explicitly distinguishes weak (decide side) and strong
(produce proof) feasible disjunction. The generic EF problem
is not solved here. No assertion that short EF rank proofs
give explicit envelopes.

## 5. Checked scope

UniqueSplit2841.lean (standalone Std, Lean 4.26): literal clause
lists, resolution derivation tree, side preservation and
same-pivot side identity, separation of an entire derivation,
empty-side refutation, resolution soundness, derivation
soundness and bit recovery from refuted branch. 8 printed
checks, one axiom-free, no sorryAx. This kernel establishes
logical separation/soundness; it is not a formalized full
proof-DAG parser, restriction algorithm, polynomial runtime,
OWF probability or object PV proof. The external restriction
proof above proves exact finite DAG algorithm.
unique_split.py creates actual historical marked raw
difference-selector CNFs for all 16 unique four-bit assignments,
with forced units plus local two-literal constraints. It builds
valid explicit compact resolution DAGs, verifies every line,
restricts selectors and rechecks the restricted proof with
actual parent references, selects a side and checks its
contradictory axioms, recovers all desired bits. 16,384 raw
verifier checks; 784 literal proof DAG lines; 64 restricted
and split refutations; 32,352 raw physical bits. Fixtures
are toy controls, not empirical evidence of cryptographic
hardness. No native EF translation/physical TM claimed.
