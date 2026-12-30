# R2857 — hard genuine local SAT-packet failures for each sound effective theory

No BRCP, variants, paid markers, unary hull or replacement PNP target.
A substantive recognized proof-complexity hypothesis gives uniformly
generated ordinary local negative instances for which no short
theory-certified failure proof exists. This does **not** establish
independence of ordinary two-sided P vs NP. It is an exact application
of the older primary enhancing-reduction mechanism to native Q.

## 1. Primary theorem and quantifiers

Goldberg–Juvekar–Kabanets, *Non-Levin NP-Hardness of Implicit MCSP and
PAC Learning under Few Assumptions*, ECCC TR26-091,
[primary June 4 2026 manuscript](https://eccc.weizmann.ac.il/report/2026/091/download/),
Definitions 8–9, Theorems 10–11, pp.14–16.
They use size simulation (existence of translating short proofs),
NOT required efficient proof-translation/p-simulation. Theorem 10,
attributed to Krajíček–Pudlák, states that if there is no
polynomially optimal propositional proof system (PPS), then for
every fixed PPS L there exists a P-uniform family ψ_n of
unsatisfiable formulas of size n such that for each k there are
infinitely many n with minimal L-proof size ≥n^k. Subexponential
version uses a fixed exponent of n in base-2 exponent. Theorem11
(also Ilango) strengthens no i.o. optimal PPS to hardness at all
sufficiently large n (for each polynomial k). The i.o. and a.e.
quantifiers refer to *short witnesses in a given fixed PPS*.
These are nonconstructive existence theorems for the family
generator given L; they do not supply a uniform algorithm
finding the code of the generator from L.

Their p.15–16 general mechanism applies when a property P[ψ]
is implied by SAT of ψ, and falsity of P[ψ] has efficiently
checkable (possibly subexponential) certificates. Such a false-P
witness proves UNSAT of ψ, so appending this witness and its
computation transcript to a PPS yields a hard P-uniform
UNSAT family on which P holds. In theorem 32, the property is
absence of inconsistent labels among outputs of a reduction
applied to φ∨ψ_n, for any input φ; a collision witness shows
φ∨ψ_n UNSAT and hence ψ_n UNSAT. The newer MIT seminar summary
describes generalized Π1 enhancement, but its newer paper is
not needed/used here. Our argument is based on the verified
older primary theorem; no cryptographic iO/WE premise needed
for the pure proof-complexity construction below.

## 2. One fixed theory-certified proof system, before selecting hard family

Fix any effective standard-sound recursively axiomatized first-order
arithmetic T (e.g. usual PV₁, S₂¹, PA, assuming standard soundness)
with standard computation-graph arithmetization of primitive
recursive native syntax and Q. For bare two-sorted versions use
the actual standard number/string coding. Proof checking fixed
T syntax can be made deterministic polynomial in a proof
record with explicit proof-checking computation, even for
r.e. axioms (supply accepting axiom-enumeration transcripts).
We do not assume polynomial-time proof *search*, and T need
not prove its own checker soundness.

R2849 provides, for every literal legal raw CNF F, the exact
native immediate-YES payload program E(F) carrying raw bits in
unreachable states. Any actual first-terminal accepted record
has YES sign and step count1. Unary degree1. Therefore for
every submitted w,

    NOREPLY(F) := ¬∃z Q(E(F), 1, F, w, z)
        ⇔ F is UNSAT

on legal marked input, and independently of w. No signed
UNSAT requirement has been added: the ordinary NO branch
merely checks failure of submitted w; it is unavailable
because this actual code always genuinely terminates YES.
The genuine positive branch requires a real Val witness. Set
w to the empty marked string from now on. This is a fixed
ordinary *local* failure instance, not ¬D/Average SAT.

For a standard program description g let Gen(g,n,F,h) be
the actual deterministic computation-graph predicate saying
g on unary n returns literal legal raw CNF F with actual
complete trace h. Define syntactically uniform sentence

    Φ_g := ∀ n≥1,F,h [ Gen(g,n,F,h) → NOREPLY(F) ].

T expresses this using its usual graph/numeral and exact native
relation. There is no condition that T proves g total, nor
requires T prove the equivalence of NOREPLY and UNSAT: external
standard soundness and exact native semantics suffice for the
proof system's soundness. The generator graph guard ensures
Φ_g has a clear semantics even if g is partial. All fixed
symbols/definitions here have the prescribed ordinary
interpretation, not arbitrary added symbols or changed Q.

Construct one fixed Cook–Reckhow system L_T for arbitrary
propositional UNSAT formulas (equivalent to TAUT by negation).
It takes ordinary formula ψ and one of two explicit certificates:
- Truth-table fallback: full truth table with every assignment
  evaluated and false. Check size before enumeration; costs
  polynomial in physical certificate. This ensures completeness.
- A tuple (g,π,n,h) with literal T-proof π of exactly Φ_g,
  unary n≥1, and explicit actual successful trace h of g(1^n)
  returning F equal (by deterministic polynomial comparison)
  to the fixed standard marked Tseitin CNF translation C(ψ).
  C includes constraints requiring original formula TRUE and
  has polynomial-size actual unary literal names. Check exact
  formula binding, actual proof, actual complete trace, legal
  raw CNF, actual C(ψ). If proof checking uses enumeration
  histories, pay them in tuple.

Soundness: T sound gives Φ_g true. Actual h yields NOREPLY(F).
Exact old native equivalence gives UNSAT(F); Tseitin
equisatisfiability gives UNSAT(ψ). Both branches output only
true unsatisfiable formulas; malformed invalid records can
output a fixed contradiction. Check polynomial in physical
record including trace and optional proof-checking history, so
genuine fixed CR proof system. L_T is defined **before** g
chosen; its checking formulas have fixed computable syntax
depending on g's actual bytes. No universal unrestricted
proof-system soundness assumption, and no reliance on T's
provability of the CR system's soundness.

## 3. Conditional independent uniform ordinary local-failure family

Apply no polynomially optimal PPS (already sufficient,
Theorem10) to L_T. Obtain standard P-uniform generator G
of UNSAT propositional ψ_n of size n with arbitrarily high
polynomial L_T hardness i.o. Let g be the fixed composite
program C∘G, returning actual marked F_n=C(ψ_n).
F_n size polynomial in n, not asserted equal n. Its output
is legal, F_n UNSAT for every standard n, hence Φ_g true
in standard arithmetic. If T⊢Φ_g, take the single fixed
proof π (and fixed verifying trace if needed). For EVERY n,
L_T-prove ψ_n via g,π,unary n and actual polynomial-time
generator trace h. The physical computation of fixed g,
including emitted actual F_n, can be represented by
explicit ordinary tape history of polynomial length in n;
fixed proof-check cost and fixed generator bytes are constants.
Thus minimal L_T-proof size ≤poly(n), contradiction to
hardness for sufficiently large k and infinitely many n.
Consequently T cannot prove Φ_g; T sound also excludes ¬Φ_g
because Φ_g true. This is a genuine conditional independence
of a **uniform local ordinary native SAT decision failure
statement** using same exact Q, degree1, trivial genuine
physical evaluation, but selected hard formula family,
not the ordinary universal ¬D asserting failure of EVERY
candidate machine and degree. In fact the failure of this
particular machine on a different easy UNSAT input is obvious.

Under stronger no i.o. polynomially optimal PPS (Theorem11),
for each k and all sufficiently large n there is no
L_T proof of ψ_n of size <n^k. For subexponential analogue,
there is a fixed exponent δ>0 and a.e. lower bound 2^{n^δ};
after C polynomial growth adapt exponent for raw F_n size
if desired. This simultaneously excludes all T-certified
uniform local failure methods represented by that single L_T.
The selected g need not be effectively findable from T;
existence suffices for the metatheorem. T cannot be the
entire non-r.e. true universal LPV theory U in this argument:
requires a fixed effective proof checker. It applies to
arbitrarily chosen fixed sound recursively axiomatized T,
not a single uniform g for every T. Simple consistency/Gödel
arguments also yield true uniform unprovable failure families;
the extra content here is proof-system minimum-size hardness
on a P-uniform family for this specific theory-certified system,
not a claim that incompleteness alone is new.

## 4. Why this does not yet transfer into arbitrary KPT negative D

If a fixed efficient predicate C(F,z) certifies *no legal
Q reply* to E(F), and SAT(F) globally excludes C(F,z), then
C defines a PPS and GJK enhancement genuinely forces selected
hard UNSAT ψ_n to have no short C-certificate. Finite unions
can be included in one system before choosing ψ_n.
For an arbitrary code e with NO on F, ordinary Q only
checks failure of submitted w. It does NOT certify UNSAT
of F. For instance a genuine immediate-NO code on satisfiable
F with invalid submitted w passes Q. Such a packet cannot
be made an L_T proof of UNSAT. Similarly a proof that
S *wins* a finite KPT source on every e,d says it must reach
some query with no acceptable response; it need not give a
short proof of NOREPLY for the designated hard ψ_n. On E(ψ_n)
it may choose an easy unrelated unsatisfiable F and fail on
that query. No-optimal gives a hard family for a fixed PPS,
not that an arbitrary adaptive KPT source's all possible
raw F must be members. Padding φ∨ψ_n keeps SAT-equivalence
when ψ_n UNSAT but does not force ordinary source queries
to share this padding; arbitrary F and submitted w remain
allowed. Thus the necessary bridge is actual proof-derived
global source confinement or a sound certificate reduction
from the selected failing key to ψ_n, not an extra assumption
about teacher coverage or resource clocks. We have not
established that bridge. The local theorem is meaningful
on its own but not conventional PNP independence.

## 5. Lean and limits

Failure2857.lean imports actual Reflect2849 native code,
checks the unmodified two-sided terminal condition using
old PCMNativeCert.decision (NO failure of submitted w only),
actual reply-existence iff real RawParser.verify, local
NOREPLY iff UNSAT, and generator soundness/completeness.
Fifth check is exact abstract polynomial size-vs-hardness
contradiction. Five fresh clean standard-axiom prints,
no sorryAx; actual native packet controls inherited from
R2849 (fresh dependency replay exactly matched: 32 full historical Q validations, six actual literal
payload code families). No new serialized T-proof checker or
universal g graph compiler claimed: those are explicit
external CR construction and theory standard-soundness.
No Lean proof of GJK/KP theorem, no novel optimal PPS
equivalence, no independence of ordinary P vs NP. No push.
