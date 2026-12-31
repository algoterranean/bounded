# R3637 — P≠NP alone gives an NP-intermediate language whose full P-decision assertion is independent, and natural QP applications

## Main theorem and scope

Assume ordinary P≠NP. There is a single explicitly specified
Ladner-type language L in NP, neither in P nor NP-complete under
polynomial-time many-one reductions, such that the usual **full
signed polynomial-decision machine assertion for L** is independent
of true universal-bounded word arithmetic U_b, in particular the
compatible full ordinary T₂ presentation with its standard-sound
axioms, and weaker theories. There is no extra circuit bound,
cryptographic assumption, or SAT upper bound. This is a constructed
NP-intermediate language, NOT ordinary SAT/P=NP independence and
not a claim of independence of Ladner's theorem itself. The
method combines classical Ladner delayed diagonalization with the
already developed C1118 physical length-cut argument, ensuring
sufficiently long genuine empty phases. Novelty of this combination
is not established; no priority claim for either ingredient.

The result uses all genuine terminal computations for every raw
input (including malformed and unpromised), and no witness-search
proxy or nominal clock replacing a paid physical record.

Additional natural corollaries: the corresponding full P-decision
assertion for **Graph Isomorphism** is independent of the same
theories if GI∉P, and for **Parity Games** if PG∉P. These use their
known unconditional deterministic quasipolynomial algorithms,
so no extra computational premise beyond the truth of each
particular negative statement. GI∉P and PG∉P themselves are open
and not asserted to be consensus (many expect P algorithms).
A single explicit model can make all fixed quasipolynomial
problems polynomial-time decidable in their internal degree
formulations simultaneously; this is not mutual independence of
all their truth patterns. The general QP growth-cut principle
already appeared in C1118 for SAT; the natural applications and
NP-intermediate construction are the points here.

## 1. Conventional full machine statements and literal scope

For a fixed standard NP relation V(F,w), with physical raw input
F and witness length polynomial in |F|, take the same historical
signed decision-machine assertion as ordinary D, using V in
place of raw SAT Val:

    ∃ E,D,legal leading fields ∀ F,w ∃ physical terminal fields,a
      [ Legal(E,D,lead) ∧
        (Marked(F) → ((TimelyYES(E,D,F,receipt) ∧ V(F,a))
                     ∨ (TimelyNO(E,D,F,receipt) ∧ ¬V(F,w)))) ].

All raw strings (including malformed instance encodings) use a
marked raw input; a malformed instance is rejected by the fixed
verifier. Degree d=|D|≥1, bound (n+2)^d for n=raw input length,
actual first-terminal trace and clipped clock. The NO branch is
checked for every submitted w, including 0; in standard arithmetic
actual first-terminal determinism forces one sign, hence this is
exactly ordinary total polynomial decision of L. YES has an actual
language witness (which a standard mathematical witness may
provide independently of the decider); NO excludes all actual
witnesses. The existential physical fields are not replaced by
numerical elapsed existence. (A fixed legal ordinary P decider
with actual polynomial histories supplies these standardly.)

For a fixed disjoint NP pair R₀,R₁, extend R3629's promise
separator atom by the unconditional implication

    Marked(F) → (TimelyNO(E,D,F,receipt) ∨ TimelyYES(E,D,F,receipt)).

So **every marked input gets a physical timely trace even on an
invalid label-witness challenge**, and all actual validated
label implications demand the appropriate sign. In the standard
structure this is again exactly total polynomial-time
P-separability of the given pair. In a nonstandard model this
is genuinely stronger than R3629's promise-only formulation
unless additional conditions hold. For example if the model
retains a witness of either label for every marked F, the two
formulations coincide: choose that valid label witness and its
actual receipt; by disjointness the receipt satisfies every
other witness challenge, and is already terminal. Checked
Coverage3637 proves precisely this conditional converse in the
abstract actual-receipt setting, without assuming trace
uniqueness. But standard disjointness and standard total domain
are NOT enough to guarantee this internal witness coverage.
Nor does the fact that R3629's self-specialized standard E_d is
globally terminating repair a different Herbrand source that
queries unlabeled traces before a later valid label for the same
input. That earlier actual sign cannot be filled after observing
its own later history. No general full separator theorem from
mere P≠UP or arbitrary ordinary OWP for the original unmodified
hard pair is obtained by this argument.

FullDecision3637 constructs both literal 14-slot formed atoms
using actual R3629 static, marked, clock, firstRecord components
and label/witness substitutions, with the same historical
quantifier prefix (actual physical witnesses incl. leading fields).
It verifies exact expansion into the stated logical forms and
bare historical nonproof transfer from an opposite UOpen model
using G3614's actual checked proof soundness. V,R₀,R₁ in this
literal construction are supplied actual `OpenFormula 2` testers.
The usual textbook LPV theorem uses its standard symbols for
all FP functions. No new arbitrary FP-to-formed-code compiler
for the specific graph/guard verifiers is claimed; **bare
intrinsic instantiation remains conditional on supplying their
actual formed testers**, although the standard/full bounded
arithmetic model theorem is external and exact for the compatible
ordinary word language. This distinguishes formula formation,
proof-semantic transport and external algorithms/cut construction.

## 2. Delayed diagonalization with guaranteed huge empty gaps

Use the fixed actual historical raw CNF SAT language S (marked
word wrapper separated from its raw body), malformed strings
rejected. Standard NP-completeness is inherited from original
Cook/raw reductions. Enumerate all ordinary deterministic
explicit polynomial-clock deciders M₁,M₂,... (accept/reject
outputs) and all ordinary polynomial-clock string transducers
f₁,f₂,... (candidate reductions). Each code carries a fixed
standard polynomial degree and clock wrapper; effective
enumeration includes every P decider and every FP reduction,
allowing malformed codes fixed defaults. Enumeration indices
have polynomial-time description decoding by standard paired
program/clock encoding. The universal simulator itself need
not run these arbitrary programs in jointly polynomial time:
we perform only a physically bounded number of its steps at
each guard stage.

Define a total unary guard g(t)∈{0,1} sequentially at stages
`t=0,1,2,...`, starting in active phase 1 with start a₁=0.
Let L(F) mean g(|F|)=1 AND S(F). Every g(t) is fixed forever
at the beginning of stage t (before any possible phase switch).
Maintain j, a_j or last active boundary B_j, current mode, and
all already determined bits g(0),...,g(t−1). At each stage
use at MOST t steps of a fixed universal search interpreter
(t+1 if t=0), restarting the bounded search from scratch if
simpler. The search only tests inputs/candidate reduction
outputs of lengths strictly less than t. If it finds no
certified discrepancy within its budget, leave the phase
unchanged. Never wait for a long computation during guard
construction beyond the allotted budget.

**Active phase j.** Set g(t)=1. Search all raw x of length
≥a_j but <t, in length-lex order, for discrepancy between
M_j(x) and S(x). Check S by exhaustive actual raw Val (finite,
no oracle). If found, finish this active phase after stage t,
record B_j=t as its last active length, and enter empty phase
j at stage t+1. Since |x|<t and |x|≥a_j, its guard bit already
was 1, so the detected mismatch is genuinely M_j≠L on x and
cannot be changed by a later phase. If active phase j were
infinite, P≠NP and M_j∈P imply some mismatch on x of length
≥a_j: otherwise correcting finitely many shorter inputs would
give a P algorithm for S. The finite search prefix through
that x takes a finite number of ordinary universal steps.
For sufficiently large t with x and all preceding shorter
words below t and that search cost≤t, the mismatch is found.
Thus every active phase entered must finish under P≠NP.

**Empty phase j.** Set g(t)=0. Insist on staying empty through
at least t=G(B_j)=2^{2^{B_j}} (in small initial stages one may
replace B_j by B_j+2). No giant threshold is ever allocated:
compare floor(log₂ floor(log₂ t)) with B_j for t≥2, handling
small t explicitly. After the minimum gap, search for a
violation of the candidate reduction f_j from S to L: enumerate
raw x in length-lex order, simulate f_j(x)=y, and require both
|x|<t and |y|<t before testing

    S(x) ≠ (g(|y|) ∧ S(y)).

Use the stored prefix for g(|y|), not recursive calls to a
future guard. If a computation/output is outside the stage
budget, the stage can simply stop its search; as t grows, every
fixed finite prefix of the ordinary search eventually fits.
For example the unrestricted search in an indefinitely empty
phase would use exact old finite guard up to B_j and zero
thereafter; running a capped prefix with known g below t and
stopping at any output of length≥t converges on each fixed
finite portion of that search. A detected mismatch is frozen
below t, regardless of all future switches. Finish the empty
phase after t on first found discrepancy, and begin active
phase j+1 at t+1. If the empty phase were infinite, L would be
a finite language (all strings of length≤B_j) and any true
polynomial-time reduction from S to it would decide S in P
by fixed finite lookup. Thus P≠NP implies a violating x exists.
Its relevant x,y and all previous computations are finite;
large enough t after the fixed minimum gap discovers it.
Hence every empty phase entered also finishes.

This construction is unconditional total as an algorithm even
if P=NP and some phase never exits. To compute g(n), simulate
stages t≤n, storing O(n) guard bits and current phase indices.
Each stage simulates ≤t steps of one fixed ordinary search
machine with explicit prior guard bits, program index, and
phase start data (all length O(t) or smaller); standard
simulation/copy overhead uniformly polynomial in t. The
encoded clock exponents of enumerated machines do not affect
that polynomial overhead, since we truncate the *actual*
universal search runtime. Sum over t≤n yields one fixed
polynomial-time guard algorithm, independent of phase index.
The huge gap test is an FP numerical comparison of logarithms,
not construction of a tower. Thus L∈NP via g(|F|)∧Val(F,w).

Under P≠NP, every numbered phase eventually occurs and ends.
Each M_j is permanently wrong on some active x; each f_j
permanently fails to many-one reduce S to L. Accordingly
L∉P and L not NP-complete. This is a standard Ladner-style
NP-intermediate language with an extra explicit gap requirement,
not a claim about natural GI, PG, factoring or arbitrary NP
language from Ladner's theorem. In particular Ladner's ordinary
conclusion without the gap property would not suffice for our
particular full-cut proof. Prior primary Richard Ladner,
[On the Structure of Polynomial Time Reducibility](https://doi.org/10.1145/321864.321877),
JACM 22(1), pp.155–171 (1975). The delayed diagonalization method
and NP-intermediate consequence are classical; the elementary
minimum-gap addition preserves both proofs. The standard
eventual finite error reasoning is external, not verified in Lean.

## 3. Full physical model of P-decidability of this L

Let A be the following one fixed ordinary deterministic total
native-program implementation: compute g(n), return NO if
inactive, otherwise run honest exhaustive SAT on the raw F
and return correct YES/NO. It may retain an ordinary verifying
assignment on YES, but the full NP decision sentence only
requires one actual assignment to be provided. The whole
fixed program is total on every raw string, including malformed.
Physical runtime on inactive lengths is ≤poly(n+2); on any
active length n at most 2^{poly(n+2)} including fixed native
compiler overhead. SAT verifier checks actual historical
raw syntax/Val; unary names and all assignment lengths paid.
Take a fixed integer a large enough so all active elapsed
bound at n≤B is ≤2^{C(B+2)^a}, and let

    d_j = 2^{(B_j+2)^a}

for the unbounded actual active-phase boundaries B_j. For
each standard k and all sufficiently large j,

    d_j^k = 2^{k(B_j+2)^a} < 2^{2^{B_j}} = G(B_j).

All active lengths n≤d_j^k therefore lie at n≤B_j: later
active phases cannot start inside the enforced empty interval.
On every such raw string, actual solver A's elapsed t is
bounded by a fixed polynomial in d_j (exponent may depend on
k): inactive case by polynomial n≤d_j^k; active case by
2^{C(B_j+2)^a}=d_j^C. Genuine packed actual first-terminal
history, certified header/static prefix and actual clipped
clock (d_j+1)(t+1)+1 encode polynomially many physical fields
in n,t,d_j, so each also has polynomial length in d_j.
All actual YES assignments have polynomial width n. For every
fixed polynomial exponent c and sufficiently large j,
d_j^c≤2^{d_j}≤(n+2)^{d_j}. Thus every actual history in such
window fits the internally quantified clock **and** actual
physical receipt length requirement. No preallocation of
(n+2)^d_j rows.

Now take a nonprincipal ultrapower of standard arithmetic/word
structure, including actual algorithms and trace functions
externally, and let d=[d_j] be the infinite anchor. Form I of
all ambient lengths ≤d^k for some external standard k, and
J the binary natural-word initial segment whose physical
bitlength lies in I (two-sorted analogue retains ALL strings
of those lengths). I is initial and closed under fixed
polynomials; J is numerical initial and closed under every
standard FP function by ordinary polynomial output bound.
The actual marked unary degree carrier of length d belongs
in J. Every nonstandard input in J has raw length≤d^k for some
fixed k. Transfer the preceding ordinary finite-window
runtime/history bounds. For that actual ambient input, the
fixed standard machine A has its genuine first terminal record
in J, with clipped clock at d valid. On YES there is an actual
V(F,w) witness of polynomial length, retained in the full cut;
on NO no ambient witness exists, hence no witness in J. For
all raw inputs, including malformed and inactive, actual
terminal sign is correct. Thus the full NP decision sentence
holds in J with A and internal degree d. No need to postulate
ambient circuit advice, selective truth, partial SAT semantics,
or source-dependent record substitution.

All standard true universal closures of bounded formulas hold
in J: the carrier is numerical initial and FP-closed, so usual
bounded formulas are absolute to the ambient ultrapower. For
bounded induction and PIND, restrict the ambient induction axiom
to any represented endpoint (or take least actual failing
value within that represented bound); absolute bounded truth
and initiality give the standard conclusion in J. This is the
compatible full T₂/true bounded word presentation exactly as
C1118. Standard-true defining axioms persist; the actual
checker data is present. Standard L∉P under P≠NP makes its full
P-decision assertion false in ℕ, whereas J satisfies it.
Soundness gives nonproof in both directions in U_b/full T₂ (and
weaker theories). The external construction is a complete
mathematical model argument, not a Lean construction of the
ultrapower or arbitrary historical parser. For the exact
intrinsic tester conditional, G3614/FullDecision3637 give bare
proof soundness and the same transfer; no arbitrary syntax
formation assumed.

Usual explicit polynomial-time equivalent representations of
this language, witness encodings with polynomial witness
projection/lifting, and ordinary native machine simulations
with polynomial elapsed/receipt overhead preserve this model
argument: the fixed Decider A is composed with actual standard
encoding maps and remains closed on the same full length cut
under these polynomial distortions. The active-gap property
is about lengths in the defined language, not necessarily
lengths in every new syntactic encoding, but all intermediate
raw lengths remain≤d^k for some fixed k so actual A runs in
poly(d). Thus the proof is not dependent on one convenient
malformed syntax. No claim of bare-PV proof equivalence between
arbitrary syntax descriptions merely because standard languages
coincide. L is still a specially constructed NP-intermediate
problem, not arbitrary SAT; this is why the P≠NP-only result
cannot solve Oliveira's conventional P vs NP nonproof question.

## 4. Unmodified recognizable QP decision problems

If a fixed L∈NP has a deterministic QP decision algorithm A on
all raw inputs, or a fixed disjoint NP pair has a total QP
separator, take an infinite s and actual unary degree d=2^s.
Use I={n:n≤2^(s^k) for some fixed integer k≥1}, retaining all
ambient strings of those lengths. Closure under all fixed
polynomials follows since for fixed c and large s,
(2^(s^k))^c≤2^(s^(k+1)). A QP elapsed bound
2^{(log(n+2))^{O(1)}} including fixed native simulation
and preprocessing stays within I on each n≤2^(s^k), by increasing
the exponent by a fixed constant factor (and absorbing small
constants). Its logarithm is≤s^C for some exterior C, hence
≤2^s=d for arbitrarily large standard s and by transfer;
thus elapsed≤2^d≤(n+2)^d. Actual full traces/clock records fit
by FP closure. All polynomial witness widths fit as before.
Same full cut proof gives internal total polynomial decision
(or full separator) and standard non-P supplies opposite
truth. One cut works for all fixed QP deciders and witnesses;
d works separately for each solver. This is the C1118
QP-growth idea applied to natural fixed languages/pairs, not
an assumption about SAT itself.

- Graph Isomorphism: standard explicit graph pair (adjacency
  matrices, legal common vertex count) YES certificate a vertex
  permutation checking edge/nonedge preservation, polynomial
  length and verifier. All malformed raw words NO. Babai's
  [Graph Isomorphism in Quasipolynomial Time](https://arxiv.org/abs/1512.03547)
  and [author's 2017 correction](https://people.cs.uchicago.edu/~laci/upcc-fix.pdf)
  give the QP deterministic theorem; the correction restores the
  QP rather than merely subexponential bound. In the cut use the
  actual first-record YES or NO and the GI verifier, with all
  short permutation witnesses retained. If GI∉P, conditional
  independence of the ordinary GI P-decision assertion follows.
- Parity Games: finite directed total arena with ownership,
  integer priorities, starting vertex, and maximum recurrent
  priority parity convention. Positional determinacy implies
  one player has a positional winning strategy. Given a proposed
  winning strategy for player b, keep only its chosen successor
  on b-owned vertices and all edges elsewhere. Compute reachable
  vertices. For every reachable vertex u whose priority p has
  parity opposite b, test if there is a nonempty cycle through
  u in the subgraph induced by priorities≤p. Existence yields
  a bad periodic path (reachable prefix may use any priorities);
  absence means every infinite path has recurring max priority
  of parity b, since eventual recurrent segments avoid greater
  priorities and repeat a vertex of max recurring p. This
  certificate is polynomially checkable by graph reachability;
  strategy width polynomial in input. Thus winner bit language
  has NP certificates for both labels; handle malformed as a
  fixed default NO with trivial negative certificate. Calude,
  Jain, Khoussainov, Li, Stephan, [Deciding Parity Games in
  Quasi-polynomial Time](https://doi.org/10.1137/17M1145288),
  SIAM J. Comput./STOC 2017, supplies unconditional QP decision.
  If PG∉P, actual full P-decision (or complete winner-label
  pair separator) is conditionally independent. Positional
  determinacy is classical and used externally, not new Lean.
  Priority compression retains order and parity, so input
  priorities of arbitrary bit width pose no QP-budget issue.

For these recognized problems the conditional premise is simply
truth of the chosen strict complexity separation, no added
nonconsensus deterministic upper bound. No claim GI or PG are
currently proved outside P, or that their non-P conjectures
are consensus. This is a full actual decision formulation,
not promise-only or a source restricted to visible witnesses.

## 5. Evidence, prior scope, limitations

QPCut3637.lean has 5 checked arithmetic endpoints, Coverage3637
has 2 checked abstract promise/full coverage endpoints,
LadnerGap3637 has 4 checked gap/frozen-error endpoints,
FullDecision3637 has 4 checked actual formed atom/negative bare
proof transfer endpoints. Total 15 principal checks, five free,
ordinary Lean axioms only, no sorryAx. The external classical
Ladner proof, actual arbitrary native solver compilation, QP
algorithm theorems, cut and model construction are mathematical
arguments rather than claimed Lean proofs.

controls.py exercises concrete tiny explicit GI bijection checks
(393; 23 isomorphic, 46 nonisomorphic pairs), parity game
positional strategy checker independently compared to enumerated
simple cycles (1,454 games; 8,202 strategies; exactly one
winning player each), real five-work-tape decision trace/clock
controls (62 including 54 malformed inputs), exact symbolic
Ladner gap inequalities (1,060 valid eventual comparisons,
160 small parameter omissions), 602 finite frozen-error checks
using historical actual raw SAT verifier. These are actual finite
arithmetic and native history checks, not implementations of
Babai/Calude or the infinite delayed diagonal construction.
Prior C1118, R3629, G3614, G3534 and G3542 as cited. No public
push, no claim conventional P vs NP/SAT decision independence
under P≠NP alone. No renewed BRCP/PaidEscape/unary-hull variant.
