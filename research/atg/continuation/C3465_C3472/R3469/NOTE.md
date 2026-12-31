# R3469 — Actual deletion-Horn source barrier for classical witnesses

**Result:** an unconditional quantitative restriction on genuine finite
classical Herbrand term sources for the standard-equivalent historical
two-sided supplied terminal/clock checker. It strictly broadens R3461:
queries can be exponentially long and have arbitrarily many distinct
variables, but a source whose reached queries use small deletion-Horn
backdoors cannot win. This is not a normalization of arbitrary PV proof
sources, not classical independence, and not a claim P!=NP alone implies
the structural restriction. The fixed-parameter Horn method is known;
the use in the actual binary-degree teacher and the native kernel are
the contribution.

## 1. One fixed ordinary honest solver, no supplied backdoor premise

Use the exact historical RawParser and CNF (PaperII.lean). For a legal
raw CNF f define κ(f) as the minimum number of variable names one must
delete (remove **all** literals on those names from every clause) such
that the resulting clauses have at most one *distinct* positive
variable per clause. Duplicates of an identical positive name are
harmless. Malformed raw words can be rejected before solving, so set
κ=0 there. This is deletion-Horn (ordinary syntactic backdoor), not the
weaker premise that some favorable assignment is Horn.

Make the positive-conflict graph: for each clause put an edge between
every two distinct positive names appearing in it. In Lean the actual
edge list may contain repeated/directed pairs; none affects covering or
the branch depth. A deletion-Horn set is exactly a vertex cover of
this graph (checked cover_iff_deletionHorn).

Run coverSearch(k,E), increasing k=0,1,... until success. It returns
empty cover on no edges. Otherwise choose first edge (a,b), branch
on adding a or b and physically filter all incident edges, decreasing
budget by one. A nonempty edge with zero budget fails. For any given
cover C of length≤k, one endpoint of the first edge is in C; erase
it from C and recurse on the filtered edge list. Proved for the
actual Lean executable search, including soundness, length bound,
and completeness. Every legal formula has finite cover, so the
iterative algorithm halts on all inputs; it finds a cover of size κ
(up to repeated elements, which can simply be deduplicated).
Total search visits at most sum_{j=0}^κ O(2^j) nodes,
with explicit graph construction/filtering polynomial in physical
raw length n. No FPT algorithm for arbitrary NP search assumed.

For each of 2^κ assignments σ to the found names B, remove any
satisfied clause and remove all other literals on B. The residual
formula is literally Horn by checked restriction_horn. Forward Horn
propagation starts with empty set S of forced true names. Each clause
with every negative literal's variable in S is triggered. If its
positive head exists and is new, add that name; otherwise if no
positive head, return contradiction. All additions preserve inclusion
of S in any satisfying model (actual checked forward forcing).
An exhausted triggered negative clause contradicts every model.
At most the number of distinct names ≤n can be added, so repeated
full scans are polynomial; at a stable set with no negative trigger,
assign exactly S true. Every clause is then satisfied: if not
triggered, some negative literal is true, else its positive head
is true. This produces an actual full-width physical Val; no
substituted symbolic acceptance. Check each original lifting:
restriction_correct and exact_residual_to_original verify exact
truth and executable RawParser.verify equivalence for the merged
function assignment. The original full-width marked assignment is
constructed by dense, not just the projected B bits. All names are
unary in the raw, so original physical valuation width ≤n.

Thus one deterministic ordinary algorithm accepts all legal SAT,
rejects all legal UNSAT and malformed inputs, discovering its own
backdoor; no backdoor certificate is supplied to the machine. Its
elapsed time is bounded by

    T(n,f) ≤ C (n+2)^a 2^(c κ(f))

for fixed exterior constants C,a,c (the standard graph/branch/Horn
proof even gives c=1 up to polynomial factors before native
simulation). Fix an implementation E_H in the historical five-work
decision tape format using a fixed standard polynomial-overhead
simulation. This can enlarge a,c,C but preserves the displayed
class. Fix any positive-step guard on immediate outputs.
The actual full native table compiler and all-time bound are
**external** standard machine proofs, not a new serialized globally
verified native solver. Lean verifies the exact actual finite
source/parser/search/valuation sublemmas. This is entirely separate
from earlier BRCP/receipt coverage work.

## 2. Strictly broader coherent historical Herbrand teacher

Use exactly R3461's standard-equivalent binary-numeric supplied
checker D_chk (ordinary full signed decision, not positive-only):
outer quantifiers ∃E,d ∀F ∃teacher tuple j ∀valuation challenge w,
with actual legal-code/marked-input, first terminal and clipped
clock checks, actual positive Val or negative ¬Val challenge.
The physical trace/clock is existentially supplied, not padded to
full power. For an alleged negative theorem in a universal actual
LPV theory, take E,d as fresh arbitrary constants and use fresh
unary Skolem teacher functions h_j(F) separately for each field,
then apply ordinary Herbrand to the resulting existential
quantifier-free matrix. This supplies finite candidate terms F_i
with final challenge terms w_i, their finite nested h-call
expression DAGs. The arbitrary teacher symbols are NOT part of the
ordinary formed Code bodies. Only actual LPV formed terms between
these calls are assumed. No automatic proof of equivalence of this
supplied checker with the intrinsic historical literal formula
in bare PV, and no arbitrary unbounded S₂ witnessing.

Choose the fixed standard code E=E_H above. For every positive
ordinary degree d define one coherent teacher interpretation:
for each marked F run the deterministic exact solver; if actual
elapsed t≤(|raw F|+2)^d, return canonical actual signed terminal
receipt, clipped clock, and genuine valuation if positive, else
dummy valuation; for malformed marked F reject via parser; for
non-timely/unmarked queries use fixed dummy fields. All replies
are defined mathematically, not required to be efficient in d or F.
Repeated queries get the same fields. The final w_i terms may be
arbitrary length and may use unrelated teacher calls: if the
candidate is genuinely decided in time, its local alleged failure
is false for **every** final challenge w_i. Thus it suffices to
inspect the candidate-expression DAGs, including nested h calls
in those F_i expressions; calls exclusively in w_i need not be
controlled.

**Two-level profile with variable length budget A(d).**
R3461 kernel LengthTaint3461.lean proved, for every actual formed
Code/Term, that an input profile (Short, b) means physical binary
length ≤b and (Long, b) means log of physical length ≤b, formalized
by Nat.size.size. From these tags the exact syntax-derived output
budget is a fixed polynomial in all input budgets, regardless of
the arbitrary notation recursion bodies. Both output tags have
physical length at most 2^A when budget≤A. No need to infer Short
for F here. Given any candidate F of raw length n≤2^A and
κ(f)≤K, the runtime bound gives

    log₂(T+2) ≤ C' (A+K+1).

If this bound is <d then the solver is timely even against the
smallest base (n+2)^d≥2^d. Actual t in binary, state/rank/width/n
metadata and other numeric indices have Short budgets
O(A+K+1). Physical terminal trace length polynomial in n,t and
fixed code, and old clipped clock length exactly
(d+1)(t+1)+1. Their Long budgets are O(A+K+log(d+2)+1).
The *positive valuation is also tagged Long*, since its full
physical width can grow with n (small backdoor does not bound
all variable names). Static rank/code fixed. This prevents the
short-witness mistake for large Horn cores. These length
estimates are standard actual receipt bounds, not a feasible
random-access or teacher simulation premise.

**Quantitative theorem.** Fix any such genuine finite winning
Herbrand source for the negative checker. Let m bound the
finite number of term/reply-budget stages in all candidate
DAGs, after freezing original E=E_H and d constants and
topologically ordering nested calls. Each stage applies some
fixed profile polynomial from R3461 or the linear teacher
bound above. Choose one fixed integer C≥2 bounding all finite
polynomial degrees/constants (increasing as needed) and set
A_0=O(log(d+2)+1). If every reached marked query and final
candidate has κ(f)≤K, and all earlier replies are timely,
a sufficiently enlarged common budget can be chosen recursively

    A_(i+1) ≤ C (A_i + K + log(d+2) + 1)^C.

Indeed use the fixed actual profile polynomial for finite
ordinary term segments, followed by actual teacher bounds.
If a final F is unmarked its matrix fails outright. Malformed
marked F has κ=0, parser polynomial time. By elementary
finite induction, A_m≤C_m (log(d+2)+K+1)^{C^m}
for a fixed C_m. Pick a fixed δ>0 with δ C^m < 1/2
and take K=floor(d^δ). For sufficiently large standard d,
log(d+2)≤d^δ and A_m=O(d^{1/2}). At each previous step,
log runtime is then o(d), verifying the timely premise
before interpreting that next reply. This closes the
induction; it is not circular use of an assumed truthful
teacher on too-large F. The honest teacher is coherent
on all low-backdoor queried formulas. The final candidate
records again give actual correct local sign, independent
of the final w_i challenge. Every Herbrand disjunct is
false, contradiction.

Consequently, **any actual winning finite source must, for
every sufficiently large standard d and this fixed honest
native solver E_H, reach at least one query within a final
candidate expression or a final candidate whose actual
minimum deletion-Horn backdoor exceeds d^δ**, for a δ>0
depending on that finite extracted source. This also
rules out κ≤d^{o(1)}, which is much weaker than poly(log d).
Queries can have length up to 2^{d^{o(1)}} under that
smaller budget, or 2^{O(d^{1/2})} under the stated fixed positive δ;
they need not be Short and can have large total support.

This is a genuine growth barrier even to sources that exploit
full huge receipt lengths by arbitrary formed terms. It replaces
R3461's semantic requirement of short F by a recognized
structural tractability condition and allows the same arbitrary
long-record computation. It does not say the first violating
query already defeats the solver, or give a generic method to
exclude that violation. In particular P!=NP, NP!=coNP, PH
noncollapse and OWF do not imply all KPT proof sources have small
deletion-Horn backdoor. We have not proved unrestricted
classical nonproof. The binary-numeric degree presentation is
essential for the initial budget; do not transfer this theorem
automatically to the old unary length-carrier exponent.

## 3. Actual syntactic source normal form (no empty promise)

For a source which builds raw CNFs by concatenating arbitrary
Horn cores with arbitrary guard literals whose names lie in one
short stock B, the needed small-backdoor property is immediate:
guardSource maps each pair (core clause, guard clause) to their
actual concatenation. Lemmas guarded_source_backdoor,
guarded_raw_parser and backdoor_append use actual
PaperII.encodeCNF / RawParser.parse. Each guard may have either
sign and arbitrary repeated occurrence; Horn cores may have
arbitrarily many clauses and fresh distinct names (including
high names in the unary-name raw syntax). Removing B leaves
at most one distinct positive name per clause. Exact append
preserves the actual marker once: encodeCNF(f++g) equals
marker-free encoded f followed by actual marked g. This is a
literal raw construction, not a promise that arbitrary raws
are equivalent to this class.

If such an external source exposes its stock via a Short-tag
actual formed term carrying a list with at least one physical
bit per entry, the number of stock entries is bounded by that
term's certified polynomial profile; thus κ≤|B| is within
Section 2's induction budget. For finite candidate DAGs of
this grammar the contradiction follows directly, even if the
long guard/core arrays are computed from massive receipt data.
The equality of an arbitrary actual proof-source query with
this constructor is **not** asserted, nor is a general formed
raw-emitter from arbitrary unbounded binary name values
claimed without physical output payment. The source class and
actual parser are checked, not an extraction of that class
from unrestricted proofs.

## 4. Literature and exact verification boundary

This is ordinary deletion backdoor parameterization, not
a new FPT SAT algorithm. Primary prior sources:
- Nishimura, Ragde, Szeider (SAT 2004), *Detecting Backdoor
  Sets with Respect to Horn and Binary Clauses*, §4 and §5,
  https://ac.tuwien.ac.at/files/pub/nishimura-ragde-szeider-2004.pdf
  gives fixed-parameter detection for strong HORN/2-CNF
  backdoors and discusses deletion; their monotone vertex
  cover reduction describes precisely the positive-conflict
  special case. We need only the simpler deletion class.
- Dowling and Gallier (1984), *Linear-time algorithms for testing
  the satisfiability of propositional horn formulae*,
  https://doi.org/10.1016/0743-1066(84)90014-1
  gives Horn SAT algorithms. Our naive repeated scan is
  polynomial and sufficient; the finite Lean propagation
  proof checks the actual literal invariants, not a runtime
  implementation of their graph linear-time machine.
- Krajíček, *Proof Complexity*, §12.2 author's primary PDF
  https://msekce.karlin.mff.cuni.cz/~krajicek/sec-12-2.pdf:
  general Herbrand source; Type closure and binary teacher
  inherited directly from R3461. R3453 was the short raw
  counterexample barrier; this extends it with recognized
  structural ease. No novel priority claim and no full
  classical independence claim.

Native controls.py implements the actual raw parser/encoding
round-trip and cover search plus literal Horn propagation.
Small random finite instances compare min cover to all subsets,
actual full Val to complete exhaustive valuation, and residual
Val after each actual assignment. Large guarded Horn instances
have arbitrary many fresh variable names and compact guard
stock, both SAT and UNSAT, not a finite SAT proof for arbitrary
F. The native historical RawParser Val checker is actually
invoked on outputs; no claim these Python tests execute the
full native five-tape algorithm. The finite graph and
actual valuation logic are kernel-checked independently.

Native final counts: 600 small legal cases, 314 SAT, 5,138
actual Val comparisons and 5,138 residual/original Val
comparisons, 600 minimum-cover comparisons, 792 assignment
branches; 30 large actual raw guarded-Horn cases (15 SAT/
15 UNSAT), 650,976 raw bits, width up to 128, minimum
deletion-Horn parameter up to 3, 85 assignment branches;
four malformed rejects and 209 sparse symbolic time bounds.

Final kernel replay: 19 clean printed principal axiom checks,
zero axiom-free, only propext, Quot.sound, Classical.choice
where emitted. This includes actual conflict cover equivalence,
executable bounded-budget search soundness/completeness,
residual/full physical Val equivalence, guarded raw parser and
append, Horn forward forced-head/negative-trigger and closed-set
actual Val theorems. No sorryAx. The external finite-growth
and Herbrand meta argument is not a Lean formalization of
universal proof extraction.
