# R2865 — a single proof of small projected range gives an actual bounded witness menu

No BRCP, coverage variants, PaidEscape or unary hull. Direct
ordinary negative-D proof-source route: substantially generalizes
R2841's uniqueness extraction to arbitrarily many but polynomially
bounded projected outputs. It handles genuinely nonlinear source
circuits if a specific **checked proof** exists. No arbitrary PV
normalization or conventional PNP independence claim.

## 1. Literal (K+1)-copy disagreement formula

Let A(x,z) be an actual raw CNF, z a list of m designated distinct
Boolean output coordinates. x includes source inputs, gate variables
and other witnesses; neither their number of assignments nor
their values need be unique. Fix an integer K≥1. Let U_K(A) be
the conjunction of K+1 independently renamed copies A_i on
disjoint original variable names. For each pair i<j introduce
fresh selector bits s_{ijlb}, for l<m and b∈{0,1}, add the clause

    OR_{l,b} s_{ijlb}

and for each such slot add

    ¬s_{ijlb} ∨ (z_i[l]=b)
    ¬s_{ijlb} ∨ (z_j[l]=1−b).

Different pairs have disjoint selector names. Exactly one selector
per pair is not required. U_K is satisfiable iff there exist K+1
satisfying A assignments with pairwise distinct z projections:
a model chooses at least one differing bit for each pair, and
conversely a tuple of pairwise distinct projections chooses a
differing bit and orientation for every pair. Therefore UNSAT of
U_K proves that the range of satisfying A projections has ≤K
members, INCLUDING empty range. No existence assumption.

All formulas here are physically marked historical raw CNFs.
Copies, actual unary variable names, new selector blocks, OR
and unit-gate clauses have polynomial total bits in |A|+K+m.
No compressed free indices. For m=0 the empty projection is
the whole menu; K=0 requires a refutation of A alone and certifies
empty range. Focus m,K≥1.

## 2. Proof-supplied polynomial-time range menu theorem

**Theorem.** From one checked literal resolution DAG refutation
π of U_K(A), compute an explicit list L of at most K m-bit words
which contains EVERY satisfying A projection. Runtime polynomial
in actual A, π, K and m. The list can contain unrealizable
words; no SAT oracle or witness is required. If the range has
exactly K members the returned list is exact; if it has fewer,
extra entries are harmless. No assumption of a short certificate
for each individual false prefix.

Proof: start with frontier {empty}. At each next bit replace
every prefix by its two one-bit extensions. The frontier covers
all satisfying projections and has at most 2K elements. If it
has >K, choose any K+1 distinct equal-length prefixes p_i and
perform the following deterministic contraction.

For each pair i<j choose a coordinate l in their present
prefixes where p_i[l]≠p_j[l]. Set s_{ij,l,p_i[l]}=1 and every
other selector in that pair to zero. This assigns only selector
variables, not any original source variable. The restricted
input U_K consists of disjoint independent copies of A plus
unit clauses on the coordinates selected for them. For each i,
all its unit constraints are included in p_i, since they came
from actual differing bits chosen consistently with that prefix.
No assumption that p_i's other bits occur among selected units.

Restrict the ONE supplied π under this selector assignment using
R2841's exact subclause replay: discard satisfied proof lines,
retain a derived subclause for every remaining line, use false-
pivot parent if pivot assigned, carry a retained parent that
already omits pivot if unfixed, else resolve retained parents.
Result is a checked resolution DAG of the disjoint restricted
formula, with at most one added line per original proof line
and no increase in literal clause lengths. This is a deterministic
polynomial operation on actual line IDs. The same π is reused
at every contraction, no new refutation search.

Each axiom belongs to one A_i block. An actual resolution step
has both complementary pivot literals occurring in its premises,
so these premises lie in the SAME block by disjointness.
Inductive provenance gives that every derived clause, including
the final empty, comes from one block. Empty input axiom has
its literal original provenance (if A already contains an empty
clause, all prefixes infeasible). Trace final empty's actual
ancestor DAG to get a refutation of the i-th restricted block.
All its selected unit constraints occur in p_i. Thus no
satisfying A assignment can extend p_i; remove that prefix.
This is a sound deletion even if the range is empty, so
invariant "covers every actual projection" persists.
Repeat until frontier size is ≤K. At most K deletions per bit.
At length m the frontier consists of ≤K complete words and
covers all actual outputs. Total at most Km restrictions of
one supplied proof; all index and output costs polynomial.
This generalizes the usual elementary disjoint-resolution
interpolation argument used in R2841 from two to many blocks.
No general novelty claim for interpolation itself; exact
prefix contraction from a cardinality upper-bound proof is
the concrete new menu application.

## 3. The actual essential-repeat bridge

Use R2825/R2841 first-context scheme, actual KPT source W and
literal raw repeated key F. Let B be canonical positive-pair
graph Horn deletion set (endpoints of deterministic maximal
matching). For each finite later candidate/metadata/summary
case, compile the actually reached first context and its
possible later source inputs into a compact Tseitin A:
z are B projections of candidate witness outputs, condition
that output is real verified satisfying assignment (or that
its Horn completion on F passes the actual verifier).
This need not be an affine source circuit. Its unassigned
inputs may safely range beyond attainable later histories.
If any later genuine verifying repeat is possible on the
case, its projection is in the range of A.

Suppose a checked refutation of the literal U_K(A) as above
is supplied/constructible FROM FIRST ACTUAL CONTEXT, with
K and literal A/proof sizes and generation cost polynomial
in that context. Then the menu theorem extracts at most K
projections, Horn completes each on actual original F,
merges original width assignments, and runs old RawParser.verify.
If later valid repeat belongs to that case, a real verifying
witness exists in extracted menu. If no later valid repeat,
extraneous outputs do not harm, verified output required.
This provides an actual first-context witness descent for
R2817, with exactly the old short summary/metadata enumeration
and staged genuine self-replay; costs polynomial per
candidate. For logarithmic affine rank over a fixed prime
the semantic upper bound gives K≤poly(L), but the **actual
proof of cardinality** still must be supplied. Rank number
or proof of rank bound does not automatically produce this
resolution refutation; algebraic-to-resolution translation
not asserted. K need not literally come from affine rank.
This strictly generalizes unique projection (K=1) and allows
arbitrary nonlinear compact DAGs with a proof-bounded range.
The complete proof-generation and original KPT-source
normalization remains missing. No guaranteed arbitrary source
D nonproof, no solver-search or ambient negative certificate.

## 4. Exact DP/arithmetization relevance and limit

Primary [Czerner–Esparza–Krasotin–Krauss, *A Resolution-Based
Interactive Proof System for UNSAT*, LMCS 22(2), May 2026]
(https://lmcs.episciences.org/18261), [arXiv v8 HTML]
(https://arxiv.org/html/2401.14996v8), §4 gives multiset
Davis–Putnam full x-resolution and cleanup; §6 Proposition17
gives competitive interactive protocol using compatible
non-standard arithmetization. Their abstract and §3.1
explicitly limit the efficiency promise to competitive actual
prover time, not generally polynomial. §7 says prover still
computes actual DP resolution proof; the verifier saves work.

If a literal full DP derivation is supplied (or a fixed order
known to yield an actual polynomial-size, polynomial-time
paid DP run), above extraction applies. Normalize each
multiset clause to its set of literals. §4's full x-resolution
precondition ensures at most one pivot occurrence per
clause. Its multiset resolvent normalizes to ordinary
set-resolvent of normalized parents. Cleanup deleting a
tautology adds no lines; removing duplicate literals
does not change its normalized set. Dropped pivot clauses
remain as proof DAG records with their original ancestry.
Thus any explicitly paid DP sequence ending with empty
yields a literal resolution DAG in polynomial cost relative
to the actual DP record, not a hidden generic search
algorithm. Our finite controls implement ordered DP with
duplicate/subsumption pruning, retain all actual resolution
parent lines, then apply repeated selector restriction.
This is proof-aware extraction from actual DP certificates,
not naïve evaluation of a #P clause-product arithmetization.

The short interactive transcript of a statistically sound
proof is NOT the above full resolution DAG: accepted fixed
random choices may give false claims, and it need not
identify the clause ancestry or which restricted block is
empty. Reading/evaluating a short response descriptor does
not materialize a proof or SAT assignment. If the actual
prover's explicit DP work is too large for the first context,
competitive overhead does not pay that work out of thin air.
A deterministic feasible multi-disjunction property for the
actual supplied certificate could replace resolution splitting,
or an independently bounded proof-preserving deterministic
DP reconstruction. No such general property established for
interactive transcript, arbitrary EF or arbitrary actual
KPT source. A binary weak disjunction decision alone does
not automatically return proofs needed to recursively split
K+1 blocks. This is the precise boundary of the application.

## 5. Why uniform generic certificate production cannot replace proof supply

R2833 ordinary uniform randomized-secure OWF plus usual
Valiant–Vazirani pairwise affine hashing yields actual
raw isolated preimage formulas with inverse-polynomial
probability. Project full verifying witness (including
seed). On isolated branches range exactly one (hence ≤K
for every polynomial allowed K≥1). If a generic polynomial-
time uniform procedure supplied a polynomial-sized literal
cardinality refutation U_K on these promises, verify proof,
extract list via theorem, test each actual witness against
raw F and recover preimage. Off-promise verify and discard
incorrect outputs. This inverts ordinary OWF with inverse-
polynomial success. Thus no such generic certificate
PRODUCER under ordinary OWFs, even allowing lists larger
than one. Does not rule out existence of short proofs
or source-specific generation from actual proof-context
already available. Same cryptographic argument as R2841;
not a new OWF assumption or theorem.

## Verification

ListSplit2865.lean (standalone Std, Lean4.26) checks arbitrary
many-side literal resolution provenance, full logical
soundness, existence of one unsatisfiable side, executable
bounded frontier deletion recursion with cover preservation,
prefix expansion and final exact-width coverage. 12 clean
printed endpoints, one axiom-free, no sorryAx. Restriction
compiler and selector-contraction-to-choice bridge are
external proof above + actual Python DAG controls, not
fully Lean-serialized.
menu.py actual literal CNFs and original native raw verifier,
five fixtures (K=1,2,3; arbitrary unprojected hidden inputs;
empty relation), paid DP certificate DAGs, checked actual
proof lines and each dynamically restricted subclause DAG,
rebuilt checked single-side ancestry. 45 actual raw checks,
470 original proof lines, 11 certified prefix deletions,
281 checked restricted proof lines, 20,541 literal raw U
bits. Exhaustive fixture projections confirm returned menus
contain all valid assignments, including unused words when
the true range is empty. These are small controls, not an
asymptotic DP claim. No push.
