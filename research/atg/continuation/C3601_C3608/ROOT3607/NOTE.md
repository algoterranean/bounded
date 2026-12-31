# ROOT3607 — proof of ordinary negative D would force super-iterated-log-rate circuit lower bounds

## Main theorem (external; exact original sentence)

Use D and fixed T₂^i+supported true bounded closures as in G3422
and ROOT3599. Let g_{h,c}(m)=E_h((L_h(m))^c), h,c fixed, and
R_h=⋃_c DTIME(2^g_{h,c}(m)) as in ROOT3599. Define A_h as the
same time bounds *with advice of length at most g_{h,c}(m)* for
some fixed c, not arbitrary exponential advice. Fixed polynomial
coding overhead is absorbed by increasing c. R_*=⋃_h R_h,
A_*=⋃_h A_h.

**Calibration.** For every fixed i≥1,

    EXP^{Σ_i^P} ⊆ A_*  iff  EXP^{Σ_i^P} ⊆ R_*.

Indeed it suffices to have ONE fixed annotated compact oracle
transcript bit language J_i∈E^{Σ_i^P} in A_h for some h,
with the same advice for all input strings at each physical
length. This removes the advice, including superpolynomial
advice of fixed iterated-log rate, without assuming any
untrusted candidate transcript correct. Polynomial advice at
h=0 is the ordinary EXP/poly situation. All-length h=0 for
i=1 is classical Buhrman–Homer; use their prior result,
not a novelty claim. R3605 distinguishes robust versus all-length
and proves the robust i=1 polynomial-advice characterization.

**Proof-strength consequence, i=1 in particular:** if ordinary
PV₁, S₂¹ or T₂¹ (in the specified exact ordinary presentation)
proves ¬D, then a single fixed language J_1∈E^NP requires
Boolean circuits larger than g_{h,c}(m) at infinitely many m,
for EVERY fixed h,c. This includes every quasipolynomial
circuit bound 2^((log m)^c), and substantially larger fixed-log-height
sizes. A polynomial-size advice bound is not a genuinely
weaker premise than the uniform counterpart. Conversely,
if J_1 has such fixed-rate circuits on all sufficiently large
lengths and P≠NP, original D is independent of the stated
T₂¹ extension (hence weaker theories). This is a nonconsensus
circuit UPPER-bound premise, not a claim that such circuits
exist or that this is a credible hardness-only resolution.

The important point is the external consequence of hypothetical
ordinary negative-D proof: it would imply huge nonuniform
lower bounds for a single explicit E^NP language, much beyond the
currently established unrestricted general-circuit lower bounds.
It does NOT prove such a lower bound unconditionally.
Higher i also admit the calibration, but their circuit-lower-bound
corollary is less informative because E^{Σ₂^P} already has
exponential-size circuit lower bounds. No claim ordinary PA
independence or a new P vs NP truth theorem.

**Robust extension.** For h=0 (ordinary polynomial advice)
and every fixed i≥1 the equivalence also holds robustly-often:
E^{Σ_i^P}⊆r.o.(EXP/poly) iff E^{Σ_i^P}⊆r.o.EXP.
More generally if the good lengths for J_i admit windows
[E_h(s), E_h(s^k)] for every fixed k, with arbitrarily large s,
the same rate-specific advice elimination and finite Herbrand
replay work on strictly interior windows of this form.
For h>0 this is stronger than merely robust polynomial-length
windows (see R3597). Do not assert ordinary robust intervals
suffice for superpolynomial advice rates. No implication from
ordinary infinitely-often correctness to the arbitrary-round
D nonproof; R3605's i.o. advice removal at base level does not
supply a robust good-length source schedule.

## 1. One language for all required compact transcript modes

Fix standard i≥1. For any j≤i, take a conventional complete
Σ_j^P language with its standard bounded quantifier characterization:
q positive iff ∃ y of polynomial explicit length such that
R(q,y) holds, where R∈Π_(j-1)^P, with explicit legality guards.
Use a single ordinary deterministic universal oracle transducer
which, on compact program and parameters of physical length m
(including the unary log cap ell≤m), expands the instance and
runs an oracle machine with oracle Σ_j^P, cap 2^ell.
It emits a complete deterministic oracle-run transcript, including
actual query strings, answers, output/length markers, status and
valid witnesses y for each YES query. Choose the positive y
by ordinary greedy prefix self-reduction using Σ_j^P queries:
each prefix-constrained existential is still in Σ_j^P.
For j=1 the verification predicate is deterministic polynomial
time, for j>1 lower-level oracle truth. For the true run no
certificate for NO is supplied. Require trailing padding
canonical after halt. Every query, witness or auxiliary record
must be physically written and length bounded by a fixed
2^{Cm}. A machine that times out returns a fixed failure/terminal
status; no unknown enormous record is hidden in its output.
The designated output bit/length mode of this *annotated*
transducer, padded to an exact requested physical input length,
is J_i. All j≤i modes are part of ONE fixed language, not separate
oracles using incompatible good-length sets. Standard level
reductions and fixed polynomial universal overhead put J_i in
E^{Σ_i^P}. It computes K_i's exact ordinary output via
standard polynomial reductions and canonical bit framing.
No object-theory oracle axiom is postulated here.

## 2. A finite roster with at least one honest transcript suffices

Suppose J_i has deterministic B with one common advice a_m
at each good m. Enumerate every possible advice string up to
the known g cap (pad canonical exact length if convenient).
For each, reconstruct the entire candidate annotated transcript
by querying B on the padded compact description and every
necessary output/length index (all at exactly m). Reject illegal
framing, oversized, inconsistent computation, malformed queries,
wrong deterministic local transitions, timestamps, invalid
positive witness lengths, etc. For j=1, verify each claimed YES
using ordinary Val or the specified fixed P verifier,
without assuming the candidate's NO answers are correct.
At most 2^{poly(m)} bits in the intended explicit transcript;
reject arbitrary candidate lengths beyond the same envelope,
so bad advice cannot force unbounded validation.

There is one honest whole candidate because the same real
a_m answers ALL bit queries correctly. The crucial logic needs
no verifier for wrong NO. Among the valid candidate transcripts,
choose the lexicographically greatest chronological oracle
answer vector (with trailing unused slots 0). If it first
differs from the honest one at some query, their previous
answers match and deterministic computation gives the same
actual query. An incorrect YES would fail the positive check.
An incorrect NO is lex-smaller than the honest candidate,
which occurs in the roster. Therefore the maximum feasible
vector is the actual oracle path, and its simulated output
the true output. Independent choice among multiple positive
certificate strings does not change the deterministic oracle
answer vector or output. AdviceRoster3607 verifies precisely
the finite roster lemma and first-divergence property; no
unrestricted assumption that all feasible prefixes can be
extended within the advice roster. It is a stronger condition
than ordinary positive witness selection but it is derived
from annotated transcript checking plus one honest advice.

For j=1 this is the classical advice-removal mechanism
in the compact actual language. Primary related:
Buhrman and Homer, [Superpolynomial Circuits, Almost Sparse
Oracles and the Exponential Hierarchy](https://doi.org/10.1007/3-540-56287-7_99)
(FSTTCS 1992; EXP^NP⊆EXP/poly ⇒ EXP^NP=EXP), and Buhrman's
[thesis, Thm4.12, Cor4.13](https://eprints.illc.uva.nl/id/eprint/1959/3/DS-1993-02.text.pdf).
Hirahara's [Identifying an Honest EXP^NP Oracle Among Many](https://doi.org/10.4230/LIPIcs.CCC.2015.244)
(CCC 2015) studies stronger probabilistic short-advice selectors
and gives related succinct lex-witness completeness. This is
also relevant prior art for ROOT3591's compact lex-max
classification; ROOT3591's new scope was the exact old raw
Val/canonical physical receipt and known-witness family, not
ordinary succinct LexMaxSAT hardness.

## 3. Recursive lower-level validation on compact descriptions

At level j>1, verifying YES certificate y requires a
Π_(j-1)^P predicate on the actual explicit (query,y).
Do NOT feed that exponentially long tuple as the next compact
input. It is available as a deterministic reconstruction from
the original compact input r, guessed advice a (length≤g(m)),
candidate provider B code, and a binary position index for the
specific query/certificate (length O(m)). Include an explicit
unary log-clock cap for this deterministic reconstruction
(the total actual time at most 2^{g'(m)}). These new compact
inputs thus have lengths at most a fixed polynomial in
g'(m), bounded by g_{h,C}(m) for a fixed larger C by the
ROOT3599 elementary rate calculus. A fixed lower-level oracle
machine on the reconstructed explicit data decides the
Π_(j-1)^P predicate by complementing one Σ_(j-1)^P oracle
query. Its complete annotated run is available via the
same J_i lower j mode at the next larger padded length.

Induction on j: base j=0 no positive oracle verification
required, just deterministic expansion/simulation;
j=1 verification direct; at j>1 enumerate lower advice,
validate lower certificates recursively, choose lex largest
lower feasible answer vector and read actual required truth
bit. Since there is a correct common lower advice at the
chosen padded length, the lower truth output is exact for
EVERY candidate higher certificate, not just the honest one.
At each level all advice candidates, all outputs and all
positive certificate validations are paid; a level adds only
a fixed polynomial coordinate reindexing g_{h,c}(m)
in the iterated-log scale before recursion. The number of
recursions along a dependency chain is the fixed exterior i,
and the multiply of total costs over at most 2^{g'(m)}
candidates/queries is still 2^{g''(m)}. This follows by
exact log-conjugation g_{h,a}(g_{h,b}(m)) =
g_{h,ab}(m) and constant-factor/rounding absorption. At h=0
it is ordinary polynomial change in compact input and EXP
time. Thus the entire deterministic simulation is in R_h.

For all-length correctness this is direct. For robust
windows, fix one common schedule of expanded lengths
m_0,m_1,...,m_i, each large enough to pad every level
descriptor including guessed advice and unary log cap.
Choose m_(j+1)=ceil(g_{h,K}(m_j)) with fixed large K.
For h=0 m_j=m_0^(K^j), for h>0 their L_h-coordinate
is at most a fixed power of L_h(m_0). On an interior
subwindow [E_h(s),E_h(s^r)] the full fixed-depth schedule
therefore lies within the original good window
[E_h(s),E_h(s^k)] for k sufficiently larger than r
and fixed i and K. Handle finite rounding and constant
overheads by enlarging K/k. All bit calls at a particular
level have that same deterministic padded length; advice
can be wrong outside the windows. No computation of a good
start needed, and the simulation does not trust the advice.
This proves robust advice removal at every fixed level,
also for all ordinary E^{Σ_i} inputs after padding
their compact descriptions into that schedule. Subsequent
finite source replay chooses longer good windows to pay
the finitely many outer stages as in R3597/ROOT3599.

## 4. Nonuniform circuit consequence and relationship to prior results

If J_i has ordinary fan-in-two Boolean circuits of size
g_{h,c}(m) for every sufficiently large m, encode one as
advice of length O((m+g) log(m+g))≤g_{h,C}(m) for fixed C;
evaluation deterministic polynomial in description length.
All candidates include the honest circuit. The theorem yields
the uniform R_h bound for the compact interpreter.
Apply ROOT3599. The contrapositive uses the SAME J_i for
all h,c and even allows any machines with matching time-rate
and advice lengths (A_*), so establishes infinitely-often
circuit lower bounds exceeding each g_{h,c} if negative D
is provable. P/poly-only corollary was already implicit in
G3422 plus Buhrman–Homer, not newly discovered; the fixed-rate
strengthening and explicit honest roster/annotation calibration
are the contributions here.

This is worth relating to current public lower-bound work:
Chukhin, Gajulapalli, Golovnev, Mihajlin,
[A Little Derandomization Goes a Long Way: Unconditional Circuit Lower Bounds using Low-Degree PIT](https://eccc.weizmann.ac.il/report/2026/313/),
November 2026, Introduction and Theorem1. It reports the
recent ETH refutation for sparse 3-SAT (2^{O(n/sqrt(log n))})
and consequent infinitely-often Ω(n sqrt(log n)) E^NP
circuit lower bound. It also gives an unconditional win-win
between NE near-maximal Boolean lower bound and constant-free
integer VP^0≠VNP^0. The latter algebraic disjunction does not
settle uniform P vs NP independence. The former known algorithm
is far slower than ROOT3599's direct SAT simulation premise
on arbitrary query sizes; it cannot on its own yield our
independence theorem. This corrects any implication that the
prior ETH claim was being used as an open assumption.
The cited paper's arithmetic proof techniques may be worth
separate exploration, but no unverified implication to ordinary
negative D asserted. Known general E^NP lower-bound status is
from that primary preprint and [Williams' ICM survey](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2014.4/ICM2014.4.pdf),
not an absolute claim nobody has subsequent work.

This consequence is focused on ordinary classical D with
genuine internal degree and receipts, not a new target encoding.
The user's credible minimal premise goal remains unresolved.
A proof of negative D could still yield all these large hard
languages; the consequence is not a contradiction with
standardly believed circuit hardness. No claimed unconditional
P vs NP independence, no PA claim.

## Verification
AdviceRoster3607.lean: two clean finite logical endpoints,
ordinary Lean axioms only, no sorryAx. It imports the prior
actual reply selection kernel; arbitrary-depth proof and
resource comparisons are external. R3605 independently verified
the base-level controls and prior art. This role does not
claim a new full oracle-machine/compiler Lean formalization.
