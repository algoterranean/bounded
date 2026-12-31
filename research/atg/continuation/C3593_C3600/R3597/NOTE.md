# R3597 — Robustly-often oracle simulation suffices for arbitrary finite negative-D sources

## Main standard-complexity theorem (external proof theory)

For a fixed i≥1 let Σ_i^P be the ordinary polynomial hierarchy
level with its fixed complete language. Use the usual charged
oracle-query model. Assume

    E^{Σ_i^P} ⊆ r.o.EXP.

The more familiar stronger inclusion EXP^{Σ_i^P}⊆r.o.EXP
also suffices. Here "robustly often" has the actual
length-wise polynomial-window definition of Fortnow–Santhanam,
not merely infinitely many individual correct strings or
one good length per algorithm. Concretely for each required
language L there is ONE fixed ordinary deterministic EXP
algorithm B, and a set S of correct lengths (every input at
that length correct), containing [m,m^k] for every fixed
exterior k at arbitrarily large starts m.

Under this premise the actual original conventional
BinaryTDec negative sentence has no proof in the corresponding
true universal formed oracle-word expansion U_i of G3422.
Consequently, using G3422's already established same-checker
ordinary LPV presentation/Σ_i-bounded truth and induction
universalization, it has no proof in ordinary T₂ⁱ on that
presentation, even with the indicated true universal
closures of fixed Σ_iᵇ/Π_iᵇ formulas. For i=1 this includes
S₂¹ in that presentation and its true universal-open LPV
extension. P≠NP supplies standard falsity of original D,
hence full conditional independence in those standard-sound
theories. If the hypothesis holds separately at all fixed i,
the same finite-proof argument applies to full T₂ with the
indicated finite-level true axioms.

Unlike the earlier G3422 EXP^{Σ_i}=EXP premise, correctness
may be entirely wrong arbitrarily far outside its robust
windows. This is a standard recognized robust complexity
inclusion, not an ad hoc alternate SAT target and not a
consensus collapse assumption. No proof of it from PH
noncollapse, OWF or P≠NP. No unrelativized strict separation
between these complexity assumptions claimed.

**Proof-strength consequence.** If the indicated ordinary
T₂ⁱ (or actual universal oracle expansion) has a proof of
original negative D, one fixed language K_i∈E^{Σ_i^P} cannot
be simulated in r.o.EXP. Thus the hypothetical proof implies
a **significant separation** in Fortnow–Santhanam's sense:
for each fixed EXP algorithm, there is a fixed polynomial
window exponent beyond which no arbitrarily large full
window avoids its errors. In particular ordinary
EXP^{Σ_i^P}≠EXP follows, but the robust obstruction is
stronger as a length-distribution condition. This is not an
unconditional computational separation.

For the ordinary true-universal-open formed language UOpen
alone, a second implication below (§5) uses the even more
permissive standard advice inclusion
E^NP⊆r.o.(EXP/poly), via actual verification of candidate
witness outputs, without asserting correctness of
arbitrary higher oracle source terms. Again no consensus
premise or strict-separation claim.

## 1. Primary definition, actual game and prior bridge

L. Fortnow and R. Santhanam, [Robust Simulations and Significant
Separations](https://arxiv.org/abs/1012.2034), ICALP 2011,
[authors' manuscript](https://lance.fortnow.com/papers/files/robust.pdf),
§2 definitions and §3 robust refinements/padding.
A robust set S contains [m,m^k] with m≥2 for every fixed k.
This indeed yields arbitrarily large starts for each fixed
window exponent: given a required threshold H and exponent k,
choose a robust window with exponent K≥k and 2^K≥H^k.
If its start m≥H use that start (since K≥k); otherwise the
subwindow [H,H^k] lies within [m,m^K]. One does not need to
compute the good starts. Negating robust simulation for a
fixed algorithm gives some fixed k and threshold such that
each [m,m^k] contains an erroneous length (with at least
one misclassified input), exactly the significant-separation
quantifier. These are their recognized robust conventions.

G3422 already proves the exact ordinary LPV same-checker
bridge and universal expansion U_i using all fixed
FP^{Σ_i^P} transducers. For the original bounded-level
LPV formulas it proves truth equivalences in U_i via
selectors/counterexamples and original Σ_iᵇ induction via
binary opposite-truth boundary. This is not induction over
new oracle-language formulas. We use that checked/theoretical
interface exactly as previously stated; do not infer a new
bare-PV conservativity claim. The expanded universal axioms
are all genuinely standard-true open sentences in those
symbols, so standard Herbrand applies to a finite proof.
The only new change here is the external time/length
simulation premise for that finite source, not a new proof
of the universalization.

G3590 now supplies an actual intrinsic formed paid-time
decoder and all-UOpen equivalence of original historical
BinaryTDec to its canonical-paid deferred version: replies
consist of an **actual unary physical elapsed carrier T**
and genuine separate assignment a. The complete marked
historical first-terminal Z is reconstructed by the proved
actual formed term (physical length bound polynomial in t,
raw length and code/rank width), and canonical successful
T is functional word-for-word. This equivalence remains
valid in any expanded actual U_i model because its
original-language reduct satisfies UOpen. By external
classical completeness a finite proof can use the reduced
paid game. Nothing here replaces T by its small binary
numeral, loses a complete trace bit, or assumes W cannot
call the physical decoder. If one prefers the original
historical full-Q field version used G3422, same simulation
below regenerates all those fields; no extra ordinary
encoding equivalence assumed. In a different bare-PV
signature where the exact prior bridge is not installed,
only the stated UOpen/verified-LPV result is asserted.

## 2. One fixed universal compact oracle interpreter

Fix i. Define one ordinary deterministic oracle language K_i
on a bitword of length m, decoding a self-delimiting payload

    (ordinary generator p, compact data x,
     oracle transducer M, unary log-cap ell,
     output mode, binary index j)

and requiring the remaining padding bits zero. Payload
index can designate a binary length bit or actual output
bit of M. Simulate ordinary deterministic p(x) for at
most 2^ell physical steps (universal overhead polynomial),
then simulate M^{Σ_i^P} on the ACTUAL resulting explicit
word for at most 2^ell charged oracle-machine steps
(including writing explicit potentially exponential
oracle queries and output). For malformed or timeout use
fixed default flag/output. This is one universal
compact-bit interpreter fixed BEFORE any proof, W or
good lengths are selected. Its running time with actual
Σ_i oracle is at most 2^{O(m)} (ell unary; fixed universal
overhead polynomial in paid explicit data), hence
K_i∈E^{Σ_i^P}. Padding is ignored except for exact
decoding/length; a fixed payload gives the same true bit
on any sufficiently long zero-padded input.

The class premise supplies one deterministic EXP algorithm
A for K_i, time 2^{m^a} for fixed exterior a after a
harmless eventual threshold, correct at every length
in a robust set S. No oracle access used by A. If one
encoding requires a self-delimiting generator label,
binary d, full schedule, ell and output index, that is
charged in the compact length. We never put a long
explicit oracle query or a long prior history into the
compact word as unpaid data. The generator p genuinely
reconstructs them by its capped run.

At a chosen length m, every output bit and binary length
bit is obtained by a query padded to exactly m in S.
Output length ≤2^ell, recovered from ell+1 length bits
with any fixed standard framing; then query all output
bits, reconstruct exact output. The same deterministic
oracle computation underlies every bit query. Even if
the transducer makes arbitrary exponentially long
adaptive Σ_i queries, they are part of the interpreted
run, not individually submitted to A. This is the
actual adaptive search/decision distinction of G3422.
One may bundle entire fixed ordinary oracle source term
and full canonical witness selector in one transducer:
on explicit preceding tuple evaluate the next oracle
source term, obtain F, then use ordinary adaptive
NP prefix-existence self-reduction (NP⊆Σ_i) to recover
an actual marked Val assignment if SAT. Output a
framed bundle of F and sign/witness (and submitted
challenge if the original pre-submitted-w game is used).
All physical explicit ordinary preprocessing, oracle
writing and prefix search takes polynomial time in the
explicit input tuple and its ordinary term output, since
the term and its composition depth are fixed. No ordinary
P SAT solver assumed.

## 3. Robust-window schedule and arbitrary finite source

Suppose a proof of ¬D in the stated U_i is given.
Herbrand supplies a fixed finite ordered source
of r actual anchor queries (and deferred w terms,
as permitted by the paid/deferred matrix). Later source
terms may inspect the COMPLETE prior real Z and a; in
U_i their fixed function symbols are ordinary
polynomial-time Σ_i oracle transducers (finite
composition of such functions stays in that class).
We evaluate them via K_i, not assume ordinary FP
if they use an oracle.

Choose exterior K sufficiently large depending on
A's exponent, W's polynomial degrees and fixed native
compiler/packing overhead below. Robust S has
arbitrarily large a=m1 such that [a,a^{K^{r}}]⊆S.
Use r exact good lengths

    m_j = a^{K^{j-1}}  (1≤j≤r).

Let L=floor(a/C) and d=2^L. C is a sufficiently large
fixed constant. E has hardwired binary d, the compact
binary length schedule, source W and interpreter A
labels, and its fixed own source label. Actual dense
native code is generated by the previously established
standard self-specializing code constructor
(ROOT2855/R3541/G3414/G3422), polynomial overhead in
these explicit compact data. In each replay regenerate
the SAME literal E, not an alternate counterfactual
program. Generate the literal d-bit canonical Dg and
actual legal native static header/rank fields. E may
compute these by fixed ordinary polynomial time in
actual code bytes and represented carrier. The schedule
binary length is O_W(log a), plus binary d length
L+1. By taking C large, fixed self-delimiting framing
and program labels occupy a small fraction of a.

At each stage j choose unary log-cap
ell_j=floor(m_j/C0) with fixed sufficiently large
C0, and use the exact m_j input length for ALL compact
bit-mode requests at that stage. Compact p_j regenerates
all prior actual physical replies and outputs the
explicit tuple for the source-and-search transducer.
It stops BEFORE interpreting its own current result.
Recipe labels constants, binary d and length schedule
paid as above, unary ell_j and binary output index
≤ell_j+O(1); choose C,C0 with fixed framing margin.
The stage transducer M_j^{Σ_i} calculates W_j's new
anchor F and true SAT sign+witness. There is no need
to calculate a deferred submitted w before answering
its own anchor (every correct sign/witness ensures
all such later challenges pass).
Marked malformed raw has true NO, unmarked zero has
canonical zero reply. False guards keep their original
literal convention. Use earliest nontrivial raw match,
not lex/type-based equality of artificial descriptors.

Ordinary E on input X computes the stage bundles until
X matches its first encountered actual nontrivial F_j,
then halts with the computed correct sign. If X does
not yet match, reconstruct the real timelined execution
of E on the earlier actual F_j. It stops at its own
earliest match and only needs STRICTLY earlier
replies. Generate actual canonical unary paid T_j
from its true first terminal elapsed t_j, and retain
the actual chosen marked Val witness a_j if YES,
zero on NO. Repeated raw keys reuse the original
actual response. G3590's decoder reconstructs full
physical Z_j from paid T_j and actual E,F_j, or
generate old physical history and clipped clock
explicitly for the historical full-Q presentation.
The canonical signed relation admits the selected
genuine witness; it does not require a particular
lex choice except the one the fixed deterministic
transducer happens to produce. Z, T and a are
never replaced with small compressed summaries.
Off-list E may default NO. It need not be globally
SAT-correct to defeat one claimed universally winning
finite source.

The finite source induction has the following ordinary
physical resource bound. At stage1 literal Dg of
length d=2^{a/C}, actual dense code fields and any
fixed polynomial in their explicit lengths fit
2^{ell_1} for C≫C0 and source exponents.
At any stage, number of compact queries ≤2^{ell_j}
plus a polynomial in compact length, and every A
call time ≤2^{m_j^a0} for fixed a0. Total ordinary
time to generate bundle ≤2^{m_j^B} with fixed B
enlarged to absorb all physical native interpreter
overhead and polynomial explicit witness checking.
Actual earlier same-code subexecution simulation and
physical record assembly also polynomial in actual
elapsed, code, raw length, d and actual rows;
the complete old clipped clock has (d+1)(t+1)+1
bits, all paid. G3590 decoder's explicit paid-word
term is FP in that same physical data, not binary t.
Any fixed source composition polynomial overhead is
absorbed by the same larger exterior B.
Thus entire prior replay and next transducer input/
oracle run cost ≤2^{m_j^B} eventually. Choose K>B+2.
Then m_(j+1)=m_j^K, so this cost <2^{ell_(j+1)}
for large a, proving the next compact generator
and oracle cap adequate. Stage exponents fixed
independently of the chosen good lengths; the fixed
code label only adds constants/compact data and
strictly earlier recursive simulations.

Finally for r fixed,

    m_r^B = a^{B*K^{r-1}} < 2^{floor(a/C)} = d
    t_j ≤ 2^{m_r^B} ≤ 2^d ≤ (|F_j|+2)^d.

Hence all actual physical terminal runs timely under
the exact original clock; no unused enormous time
horizon materialized. Actual traces and witnesses
accepted by the standard native checker and the
checked paid/canonical projection. YES has real
Val witness, NO actual UNSAT so every marked
submitted witness invalid, canonical guard passes.
Every actual deferred w test therefore succeeds on
this one genuine finite interaction, regardless
of inspecting all prior records. This contradicts
universally winning W. No computability of a good
window selector and no uniform proof-to-program
compiler in the object theory claimed.

## 4. Slower all-length algorithm and exact limit of ordinary robust windows

The companion ROOT3599 quantitative theorem uses all-length
ordinary decision time bounded by
2^{2^{(log m)^a}} on the same compact interpreter,
instead of EXP. Here is the separate good-length
issue. The above physical replay estimate becomes
2^{2^{(log m_j)^B}} (fixed B). Next compact length
must pay log actual runtime of order
2^{(log m_j)^B}. For B>1 a power m_j^K may not.
Ordinary polynomial robust windows **do not by
themselves guarantee the needed superpolynomial
stage spacing** for this algorithm time bound.

A sufficient exact length pattern for the slower
time bound is that its single correct-length set has,
for every fixed k, arbitrarily large stretches

    [s, 2^{(log₂ s)^k}].

This is stronger than ordinary robust windows and
not presented as a standard Fortnow–Santhanam
complexity class or consensus premise; it is the
explicit sufficient length geometry, or one may
use isolated finite chains with the same spacing
and endpoint bound. Start m1=2^p inside such a
stretch (smallest power of two ≥s); for fixed
C'>B and r define

    m_j = 2^{ p^{(C')^{j-1}} }.

For a fixed k>(C')^{r-1}+1 these lengths fit one
stretch for large s (p≈log₂ s). Log-cost at j
is at most 2^{(log₂ m_j)^B}, dwarfed by
m_(j+1)=2^{(log₂ m_j)^{C'}}. Thus every earlier
paid generator fits next cap. Its final log-cost
is 2^{p^{B*(C')^{r-1}}}≪2^{floor(m1/C)}=d
since m1=2^p and any fixed polynomial in p is
o(2^p). The same actual finite proof source is
defeated. This is the robust-length complement
of the root's all-length quantitative weakening,
not a new all-length theorem.

**Pattern obstruction.** For example choose p_j>j,
grow p_(j+1)>2^{j p_j} and p_j very fast, and let
S consist of disjoint intervals
[2^{p_j}, 2^{j p_j}]. This is robust in the usual
definition, since each interval is a j-th
power window. But for m in its j-th interval
and p_j sufficiently large, a next length
≥2^{(log₂ m)^2} exceeds 2^{j p_j};
the next interval starts beyond 2^{2^{j p_j}}
≥2^m. Hence no length in S can satisfy that
required next-stage lower bound and also the
physical upper endpoint 2^{o(m)} (indeed ≤2^m)
for those m. For any fixed exponent B>1
choose p_j growing enough that p_j^{B−1}>j;
the same separation works. This is only an
abstract good-length pattern showing ordinary
robustness does not alone establish the proposed
stage chain, not an unrelativized strict
complexity-class separation and not impossibility
of some different interpreter/padding method.

RobustSchedule3597.lean checks exact stage chain,
within-window bound, binary logarithmic clock
bound, square-log side, and gap separation.
Asymptotic complexity and first-order proof
transport external, as above.

## 5. Robust compact advice: ordinary UOpen only

Suppose instead E^NP⊆r.o.(EXP/poly) in the standard
robust advice sense: one deterministic EXP algorithm
with a polynomial length advice string at each
length, common advice for ALL inputs at a good
length in a robust set. Use fixed K_1 interpreter
only to calculate actual ordinary adaptive
SAT-witness search on deterministically generated F.
For an ordinary UOpen finite source, g_j itself is
ordinary FP, hence p_j directly regenerates it
using actual previous selected replies; no higher
oracle term simulation is required.

At chosen good m_j enumerate every candidate
advice string of length ≤m_j^c. For each candidate,
run the compact bit algorithm on all required
output positions and binary framing lengths with
the SAME advice padded to m_j. Cap reconstructed
output by the true declared 2^ell_j physical
bound; discard malformed or overlength candidates.
Verify each candidate's actual marked assignment
against exact raw Val on the deterministically
regenerated F. Select the first valid witness,
or report NO if no candidate verifies. One common
correct advice makes all queried output bits of the
canonical underlying search transducer correct,
so positive F necessarily yields a genuine
witness. Negative F has none irrespective of
how badly other advice candidates lie. No need
to hardwire a long advice string into E's public
code or into prior compact generator recipe.
Enumeration factor 2^{poly(m_j)} absorbed into
the same fixed B stage bound. Deterministic
first valid witness choice permits exact
recursive replay of E's physical history and a_j.

Consequently ordinary UOpen⊬¬D under this robust
advice premise by the same all-finite-round
argument. At P≠NP get conditional independence.
The same all-length advice observation was R3549
(and Buhrman–Homer's all-length collapse noted
there); the robust window version does not
simply inherit an all-length equality. No claim
strictly weaker in the unrelativized world.
For T₂ⁱ universalization source terms may be
oracle computations themselves. Merely trying
all advice and verifying Val does NOT verify
those arbitrary oracle outputs, and can change
the challenger terms' actual values. Thus this
advice variant is explicitly ordinary UOpen
only. It is not permission to replace a higher
oracle source by an arbitrary guessed branch.

## 6. Comparison, recognition and remaining gap

R1531/ROOT1535/L1538 already derive actual
model independence under linear-exponential
oracle collapses and robust/geometric good
length windows using unary output model routes.
R3541 direct finite-source result uses isolated
good compact lex-witness lengths, with exact
polynomial-separated finite chains. R3549
weakens to easy witnesses/advice. G3422
already gives the full all-length EXP^{Σ_i}=EXP
proof-theoretic theorem with actual higher-level
oracle truth terms. ROOT3367 has ordinary
robustly often SAT in P independence and
its incompatibility with standard OWF
(efficient inversion on robust windows).
Fortnow–Santhanam's robust simulation framework
and finite-chain padding are classical.
The increment here is the standard recognized
robust simulation premise for the actual
G3422 higher oracle universal interpreter,
with the G3590 canonical paid carrier/decoder
and exact finite stage budget; the analogous
ordinary robust advice extension and the
separate log-window requirement for root's
slower time bound. No broad novelty priority,
strict logical separation or all-model PA
equivalence asserted.

The extra collapse/robust ease assumptions
are not consensus; ordinary PH noncollapse
doesn't imply them. A robust equality may
coexist with a separation at infinitely many
widely separated lengths, but no unrelativized
compatibility proof with PH infinite is given.
The source-specific count/teaching-recovery
criteria of R3581/R3589 remain restrictive:
a finite proof's current positive canonical
fiber count may be enormous, and neither
physical paid time nor canonical trace
functionality implies small teaching dimension
or an efficiently selected full witness.
ROOT3591's exact lexicographic complexity
boundary and related local known-count
selectors prevent treating a convenient
canonical a as automatically easy. The
unrestricted conventional P≠NP-side
independence from credible hardness assumptions
remains unresolved.

## 7. Verified support

RobustSchedule3597.lean: six clean Std principal axiom
prints, zero axiom-free, no sorryAx/errors/warnings.
controls.py: 18 actual raw output bundles reconstructed
using fixed tiny padded lengths, 513 compact bit
fixture queries, 446 actual historical Val evaluations
inside the bit decoder, deliberately wrong off-good
candidate output, 18 actual native Q paid horizon
replays (36 unary elapsed bits and 4,272 physical
packed trace bits, reconstructed exactly).
Candidate advice kept identical across all bits.
Not a universal compact oracle interpreter
implementation or proof of robust simulation.
Symbolic schedules check 90 ordinary robust windows,
38 log-window paid schedules, 24 separated gaps
without allocating giant physical histories.
Replay pinned Lean4.26 Std and old native Q packer.
Source/log/replay hashes sealed. No commit/push.
