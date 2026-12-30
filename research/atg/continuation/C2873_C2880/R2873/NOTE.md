# R2873 — unconditional resolution barrier for the exact R2865 cardinality certificate

No BRCP, paid, unary hull or changed D. This is an exact
proof-complexity obstruction to automatically certifying a
genuinely small projected range from ordinary source syntax.
Unlike prior OWF producer barriers, it rules out existence
of short **literal resolution proofs** in a trivial polynomial
range/menu example. It does not rule out menu extraction by
other methods or establish ordinary PNP independence.

## 1. A concrete source whose menu is easy and cardinality proof hard

Let A_K(z) be literal exactly-one Boolean CNF on K actual
coordinates (one all-positive clause and all pairwise
negative clauses). Its K satisfying projections on full z
are the K standard unit vectors. Enumeration of ALL actual
marked full assignments is immediate in O(K²) bits/time.
Raw F has polynomial physical length in K including the unary
literal labels. It is a particularly simple native source
projection, no #P complexity nor one-way functions.

Form the exact R2865 U_K(A_K), not an alternate pigeonhole
encoding: K+1 disjoint copies of A_K and per-pair differing
coordinate/orientation selectors s_{ijlb}, with pair OR and
implications s_{ijlb}⇒(z_i[l]=b), s_{ijlb}⇒(z_j[l]=1−b).
Original proof only ordinary literal resolution. All copies
and new names polynomial physically in K (O(K³) selectors,
O(poly(K)) actual unary-index bits). U_K is unsatisfiable
by cardinality ≤K, but has no polynomial-size resolution
refutation.

**Theorem.** Every literal ordinary Resolution DAG of
U_K(A_K) has size exp(Ω(K/(log(K+1))²)). In particular the
same bound applies to every explicit DP resolution refutation
of this exact cardinality formula, despite the trivial menu.

Proof: apply *one explicit literal substitution*
    s_{ij,l,1} ↦ z_i[l],
    s_{ij,l,0} ↦ false,
    z_i[l] ↦ z_i[l].
The pair OR maps to the already present pigeon row
OR_l z_i[l]. An active b=1 left implication becomes
¬z_i[l]∨z_i[l], tautological; the right implication
becomes ¬z_i[l]∨¬z_j[l], exactly the between-pigeons collision
clause. Both inactive b=0 implications become tautologies
due ¬false. The K+1 original one-hot clause sets remain
unchanged. Thus the set of NONTAUTOLOGICAL and NONTRUE
substituted clauses is EXACTLY standard functional pigeonhole
FPHP_K^{K+1} (duplicates harmless, original row and same-
pigeon at-most-one plus all inter-pigeon exclusion clauses).
This uses variable IDENTIFICATION as well as constants,
not an assignment restriction to selector bits.

Exact resolution substitution replay: scan original DAG
and discard every substituted clause containing a true
constant or complementary variable pair; remove false
constants and duplicates from remaining clauses. Maintain
each remaining transformed clause via a derived SUBCLAUSE.
At a resolution step C=(L\{p})∪(R\{¬p}), if transformed C
is nontrue/nontautological:
- If substituted pivot is constant, the falsified-pivot
  parent is nontrue/nontaut and its retained subclause
  is contained in transformed C. The other parent can be
  discarded.
- If mapped pivot is literal u, parents have respective
  mapped remaining literals plus u/¬u. If one parent
  maps true or tautological it cannot be from any literal
  in transformed C. It must be due to its pivot colliding
  with opposite literal in its remaining part; in that
  case transformed C contains this opposite pivot and the
  OTHER mapped parent is nontrue/nontaut and contained
  in C. Reuse its retained subclause. Both parents cannot
  be tautological here.
- Otherwise both mapped parents have retained subclauses.
  If either omits its designated mapped pivot, reuse that
  subclause. If not, resolve the mapped subclauses on u
  (swap parent order if polarity mapping reverses).
  Result is contained in transformed C. Additional aliases
  to the pivot do not invalidate inclusion.
The empty clause maps to itself. Initial clauses are exact
FPHP axioms; no semantic inference or weakening rule
required. At most one new resolution step per original
line, no clause-length increase. Hence a refutation of U_K
gives no larger refutation of FPHP. Invoke verified primary
[Razborov, Resolution Lower Bounds for the Weak Functional
Pigeonhole Principle, TCS 303 (2003), 233–243]
(https://doi.org/10.1016/S0304-3975(02)00453-X),
[open ECCC TR01-075 primary PDF]
(https://eccc.weizmann.ac.il/eccc-reports/2001/TR01-075/Paper.pdf):
every resolution proof of FPHP_n^m has size exp(Ω(n/(log m)^2)).
Take n=K,m=K+1. No assertion that original nonfunctional
PHP lower bound transfers merely by adding functionality;
this is the FUNCTIONAL theorem. Prior theorem is of course
not novel; new exact application is to the R2865 selector
certificate. Physical raw encoding is polynomial, so
bound superpolynomial in its length. No EF lower bound.

## 2. Actual ordinary native reached-repeat fragment realizing this range

Use F=A_K as raw first key and G=A_K with extra tautological
clause z_0∨¬z_0 (same exact K witnesses, distinct raw words).
Construct a legal actual native code E_K that moves right
from the left sentinel to the first distinguishing raw
position of F and G and then terminates YES on the observed
G symbol, NO otherwise. Actual dense transition table has
one live state per scanned position, explicit 972 scan rows
per state, legal five-tape actions; degree d=2 pays actual
time (at most raw length+2 on F,G), no huge artificial
time marker. Thus actual Q chronological play on this code:
- Student's first query F with all-zero invalid submitted
  witness; true NO first-terminal packet is a legal answer.
- Student next queries G. Actual code has first-terminal YES.
  Any legal Q answer contains one of exactly K marked
  one-hot witnesses. Importantly all these choices are
  genuinely possible (same actual history, different witness).
- Student repeats original raw F and submits this very
  selected G assignment. It verifies on F. Its prior
  deterministic true NO history cannot supply any valid
  Q answer to the repeated challenge.

This is a real reached source witness dependence on
a legitimate teacher answer, not simply an unachievable
input to a generic unconstrained Boolean circuit. Controls
create actual E,F,G, execute genuine first terminal, pack
true physical history and cap, and test each possible helper
assignment and repeated witness. For this concrete fragment
the exact first-context witness projection relation can be
A_K itself (G's extra tautology does not change range;
one-hot formula includes all fields relevant to projection).
Canonical Horn graph of F has edges from its long positive
clause; the full one-hot vector is a valid choice of
distinguished output, or for even K maximal-matching
backdoor equals all K. Yet even on this truly small actual
teacher image, cardinality certificate requirement
U_K(A_K) is superpolynomial.

Scope: This three-stage fragment wins on the constructed
code family, not on every possible deterministic solver.
It is NOT a proof that its first query is indispensable
for every alternative winning strategy (one-hot can be
enumerated easily); an arbitrary minimal extracted source
may omit it. This is precisely why the proof-size
obstruction is stronger than a dummy query argument:
the menu is EASY, yet the specified resolution certificate
is intrinsically hard regardless of how we rearrange
query occurrences, when supplied for this actual relation.
It refutes automatic polynomial certificate existence
from small projection range alone, NOT every possible
proof-aware normalization technique or extraction of a
menu by other methods. Other equivalent encodings or
stronger proof systems may have small proofs.

## 3. Implication for next ordinary KPT route

R2865's supplied-proof menu extraction remains correct,
but now cannot be promoted to universal range-certified
normal form even if a candidate ordinary source has only
poly-many possible actual repeat witnesses, and even if
range enumeration can be done with no search. In several
interesting cases e.g. one-hot value sets a source compiler
should infer/menu direct structural generators rather than
demand a global K+1-copy inequality refutation. Czerner et
al's interactive certificate competitive with actual DP
does not remove this lower bound on the underlying literal
DP derivation; small interactive communication is not paid
small DP prover runtime. No assumption that a minimal
unknown winning PV source must contain our example. The
real missing general proof step remains witness descent at
essential repeat keys; no generic choice oracle or
certificate-generation condition justified.

## 4. Verified scope

PigeonSub2873.lean standalone Std checks exact substituted
literal selector OR, inactive clause tautologies, active
left tautology, collision right clause and unchanged
pigeon/functionality clauses. 7 clean printed audits,
3 axiom-free, no sorryAx. Full resolution substitution
preservation proof external as above, actual finite DAG
transformer in pigeon.py. This builds U_K and FPHP via
actual unary-index historical raw encoding and verifies
each original and projected resolution record by actual
parent indices. It also runs actual native E_K/F/G
fragment via G2004 exact packer/checker. Prior R2865 controls
repeat on import and counted separately. Asymptotic
Razborov lower bound cited, not formalized in Lean.
No push.

Actual new finite replay totals (excluding imported dependency
fixtures): K=1,2,3 U/FPHP original/projected proof lines 12/6,
78/25, 290/83 (380/114 total), 18,978 native raw bits and six
historical raw checks. Two real K=2,3 native reached fragments
use 1,524,154 and 3,907,576 actual code bits and genuine
first-terminal elapsed 56 and 134. All 26 actual historical
Q checks pass. This explicitly tests every helper candidate
width bit vector for K=2,3, accepting exactly one-hot YES
and rejecting exactly one-hot challenge against previous NO.
