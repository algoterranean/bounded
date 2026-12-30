# R2881 — shared short seed functional-dependence proof bypasses the PHP cardinality barrier

Direct negative-D actual source track; no BRCP, paid markers,
unary hull or modified target. R2873 proves the exact global
K+1-copy range-cardinality certificate can be resolution-hard
even on the trivial one-hot menu. This cycle gives a different,
genuinely cheaper proof-bearing normalization: a SINGLE
two-copy refutation asserting functional dependence on an
explicit short seed. The reconstruction function need not
be supplied or be visibly encoded in the original source.

## 1. The exact proof-supplied shared-seed theorem

Let A(x,z,s) be an actual literal historical raw CNF where
x are arbitrary (possibly numerous) hidden source inputs
and auxiliary gates, z is a designated m-bit projection,
and s is an explicitly designated h-bit seed (disjoint
coordinates). A captures candidate repeated witness via
the actual first-context source compiler, including the
validity condition. Seed may itself be a function of
hidden observations or of the projected witness; no known
inverse/decoder and no seed-surjectivity premise.

Form the literal shared-seed two-copy difference CNF

    U_s(A) = A(x,z,s) ∧ A(x',z',s)
             ∧ (z differs from z').

Use exactly the R2841 difference-selector encoding:
fresh selector q_{l,b}, disjunction of all selectors and
two implications q_{l,b}⇒z_l=b, q_{l,b}⇒z'_l=1−b.
Copy variables are disjoint EXCEPT the h seed variables,
which are literally identical names. All widths and unary
name costs physically paid. It is unsatisfiable iff every
fixed seed's range of satisfying projections has at most
one element, regardless of multiplicity of hidden x.

**Theorem.** Given one checked literal ordinary resolution
DAG refutation π of U_s(A), compute an explicit menu of
at most 2^h m-bit vectors covering EVERY satisfying A
projection. Time 2^h · poly(|A|+|π|+m+h); no SAT oracle,
known output decoder, or witness needed. Output may include
vectors for seeds with empty fiber.

Proof: for each of 2^h seed strings b and output bit l,
restrict π by fixing actual shared seed variables to b
and fixing difference selectors so only q_{l,0} is true.
The restricted input is now exactly
    [A(x,z,b) ∧ z_l=0] ∧ [A(x',z',b) ∧ z'_l=1]
on disjoint independent variable sets. All literal
restrictions follow R2841's checked subclause replay
algorithm on original proof IDs; if restricted clause
satisfied remove, if pivot fixed reuse restricted false
pivot parent, else resolve or reuse retained subclause.
At most one retained proof line per original, no new proof
search. Since no shared seed variable survives, the
disjoint-side actual resolution ancestry theorem R2841
applies: final empty's proof is from one side only. Choose
candidate bit opposite that side's fixed literal.
If any A assignment exists on seed b, every projected
assignment on that seed must have the extracted bit.
Repeat for all m coordinates. Thus exactly one extracted
projection per seed contains all valid values; when no
assignment exists, choices harmless. Use actual Val after
any Horn completion when using the menu.

This differs materially from R2865: number of copies
fixed TWO, and formula/proof sizes can be polynomial in
h, m, source circuit size even though 2^h huge. No global
K+1-copy pigeonhole certificate, no direct proof of
cardinality. Seed labels are not required to be unique
across projected values in one direction beyond
functional dependence (several seeds can map to same z).
No claim a bound on semantic range implies existence
of efficient seed circuit and supplied proof.

## 2. Explicit polynomial bypass of R2873's exponential literal U_K

R2873 A_K is actual exactly-one CNF on K projection bits,
with easy menu K standard unit vectors. Its global
K+1-copy cardinality formula U_K needs Resolution size
exp(Ω(K/log²(K+1))) via exact literal substitution to
Razborov's functional pigeonhole principle. Now introduce
h=ceil(log₂ K) shared seed bits s and add to each copy
the literal clauses

    ¬z_i ∨ (s_t = bit_t(i)),

for i<K, t<h. For every one-hot vector, the unique
seed encodes the selected index; therefore no output is
lost. These are genuine literal gate/index consistency
clauses, not semantic free labels. One-hot row and pairwise
same-side exclusion remain literal axioms. The two copies
agree on actual seed names.

Construct π of polynomial length by explicit resolution:
1. For each ordered i≠j pick a bit t where their binary
   indices differ and resolve the two actual index clauses
   on s_t. This yields ¬z_i ∨ ¬z'_j.
2. For each i, resolve the right all-positive one-hot row
   successively with the K−1 cross-index exclusions
   ¬z_i ∨ ¬z'_j for j≠i. Result ¬z_i ∨ z'_i.
   Symmetrically get ¬z'_i ∨ z_i from left row.
3. Each difference selector asserts opposite actual values
   on corresponding coordinates. Resolve it with the
   appropriate equality implication and other selector
   link to derive ¬q_{i,b}; resolve all these with the
   positive selector disjunction and derive empty.

O(K²+K log K) actual clause records including axioms;
literal widths/indices polynomial in K. Some chained
resolvents retain long rows, still total proof bits
polynomial in K. No need to infer exponential full
U_K refutation. This proof is a true polynomial
**separation of certificate requirements** on the exact
same projected relation (with explicit short seed
extension), not ordinary resolution simulation of the
hard U_K. Existence of added seed clauses is an explicit
extension of possible hidden witness data preserving
the projection; not a restriction to a smaller subset
of genuine witnesses. Full EF lower bound not asserted.

## 3. Actual KPT first-repeat certificate criterion and limits

Use R2825/R2841/R2817 first-context reduction. At the first
literal key F, the actual source compiler builds A capturing
the range of possible candidate later verifying witness
projections on canonical Horn backdoor B, for each finite
metadata/summary case. If it can construct such an
explicit h-bit seed extension and a genuine resolution
refutation U_s(A) in polynomial time in the known first
context and its charged summary/metadata, and every
actual valid later projection is covered by that relation,
the shared-seed theorem returns the first-context
candidate menu without requiring an a priori reconstruction
program. Horn-complete each projected vector on actual F
and validate with historical RawParser.verify. This yields
witness descent for any genuinely verifying later repeat
in the captured cases. Empty fibers and malformed proof
inputs cannot invent a satisfying assignment: verify proof
and candidate or use empty extras. The source condition
only asserted for actual needed cases; all computations
bounded and defined on other inputs.

If h=h(d)=o(d) (or sufficiently small linear rate for the
fixed source), plus other charged summary bits in R2817
within same budget, its 2^h multiplier is paid by staged
genuine native self-replay. The physical prior histories
are still reconstructed exactly in strictly earlier
phases; no descriptor treated as teacher response.
Consequently a hypothetical flattened finite KPT source
of a proof of negated D with this proof-derived property
at every essential repeated positive query is defeated
by R2817, using actual code and actual first-terminal Q
records. This is a concrete unconditional restricted
source nonwinning theorem (assuming the supplied-source
representation boundary), not a general theorem about
all proofs of ¬D. Even h=0 proof supply can be
cryptographically hard in general by R2841/R2833,
so no implication from P≠NP, PH noncollapse or ordinary
OWF alone has been derived. For h>0, existential small
semantic range does not give efficient seed function or
functional dependence proof. Bare PV proof extraction
does not obviously supply literal resolution refutations:
arbitrary EF proof and source validation not automatically
convertible. A general negative D proof defeat needs
exactly a source-normalization theorem eliminating
this missing condition. No generic SAT reflector.

Controls use actual reached R2873 native fragment:
first F one-hot receives genuine NO to invalid submitted
witness, helper G (same one-hot relation plus taut clause)
receives genuine YES, repeat F with witness from helper
would invalidate previous NO. All legal helper assignments
are represented in the actual seed-extended relation.
Extract the complete menu from supplied shared-seed proof,
not by enumerating one-hot constraints directly, and fill
the actual native witness field; actual Q on G accepts
each recovered witness, while repeat F rejects same prior
NO. This is a live witness-dependence fragment, NOT a
proof of indispensable first query for every alternative
strategy or a universal winning proof source. The exact
structural bypass addresses R2873's cardinality obstruction
and gives a plausible concrete syntax form to seek in
essential repeat sources, without asserting it always holds.

## 4. Verification and counts

Seed2881.lean imports historical PaperII, proves same-seed
one-hot functional uniqueness under injective code
(injective binary index in actual fixtures), exact seed
menu coverage and genuine RawParser.verify selection,
two literal resolution steps for cross-index exclusion
and selector elimination, plus singleton-fiber logic.
6 clean prints, 1 axiom-free, no sorryAx.
The executable actual two-copy proof constructor,
restriction/splitting and complete seed menu decoder are
in seed.py. General formula/DAG restriction and timing
bound external as above, not full Lean proof-source compiler.

Five actual K=2,3,4,5,8 fixtures with h=1,2,2,3,3:
729 actual original resolution records, 10,006 restricted
records checked by actual parent indices, 26,337 historical
raw shared-seed CNF bits, 31 actual old raw verifier checks.
All valid one-hot vectors recovered; invalid seeds may
produce arbitrary candidate, filtered by actual Val.
14 NEW actual full Q validation checks on extracted
menus for K=2,3. Imported R2865/R2873 prior controls
also replay; NOT counted as new. No asymptotic claim from
finite controls; exact polynomial proof construction
given separately. No push.
