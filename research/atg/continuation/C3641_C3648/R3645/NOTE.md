# R3645 — audit of delayed-diagonal full decision independence; actual formed verifier and internal-implication obstruction

## 1. Audit verdict on R3637

The delayed diagonal and full physical model proof are sound in
the stated external ordinary LPV setting. In particular:

* A fixed g(n) guard is computed by n sequential stages, each
  performing only t physically simulated steps of ONE fixed
  universal search interpreter at stage t, with actual prefix bits
  g(0..t−1) and phase data as input. The varying exponent in the
  enumerated clocked decider/reduction does not enter the guard
  runtime bound: the simulator is physically truncated, not run
  until that candidate's nominal clock. Its setup/step overhead
  polynomial in t, data and program-description lengths yields a
  fixed polynomial runtime summed through n. A reduction output
  not shorter than t is not used to certify an error. The full
  search may restart each stage; for an infinite phase every
  fixed finite initial portion eventually completes.
* An active phase j that never ends would make L agree with SAT
  on all sufficiently large lengths. Since M_j is a fixed P
  machine, P≠NP ensures a finite actual disagreement with S at
  some length above phase start; that finite search eventually
  finds it. If an empty phase never ends, L is finite; any
  polynomial reduction from S to L would decide S in P, so a
  finite actual mismatch eventually found. All mismatches use
  lengths <current stage and are permanent. Both end even after
  forcing the extra huge initial empty interval. Consequently all
  phases occur under P≠NP, diagonalizing every clocked P decider
  and every clocked FP many-one reduction. The construction is
  total even if P=NP; in that scenario it might stall forever in
  a phase, but L is always NP. Thus ordinary standard truth
  L∈P iff P=NP. Under P≠NP, this fixed L is NP-intermediate,
  explicitly NOT an NP-complete representation of SAT.
* Gap threshold 2^(2^B) is not materialized: comparison with
  ordinary t uses floor(log₂ floor(log₂ t))≥B, with t small
  handled separately. The previous active boundary B tends to
  infinity since phases advance and each minimum gap huge.
* For a fixed decider A of L (guard then honest brute SAT),
  choose a fixed a large enough that its elapsed on any active
  raw length≤B is ≤2^{C(B+2)^a}. This includes actual fixed
  compiler/simulation overhead. At inactive lengths elapsed is
  polynomial in raw length. For d=2^{(B+2)^a}, any fixed k has
  d^k<2^(2^B) eventually; therefore every active input of length
  ≤d^k has length≤B. Both elapsed and full physical record/clock
  are bounded by a fixed polynomial in d at that window. The
  actual clipped clock is (d+1)(t+1)+1, d is the physical unary
  degree carrier, and no large nominal timeout rectangle is
  allocated. Since poly(d)≤2^d≤(n+2)^d eventually, each actual
  receipt is timely in the principal cut at [d].
* J retains every ambient word of length polynomial in the
  anchor, is numerically initial and closed under every fixed
  FP word function, and contains the degree carrier itself.
  Every actual affirmative SAT assignment of represented width
  is retained; no false negative is obtained by omitting a
  witness. Bounded formulas are absolute to the ambient standard
  ultrapower, so each true universal-bounded axiom holds and
  ordinary bounded induction follows by the bounded initial
  interval argument. L's full signed terminal-decision assertion
  D_L holds in J, standard false if P≠NP. This includes ordinary
  compatible full T₂, not arbitrary PA. It is not simply a
  promise or search-only statement.

The proof does not prove D_L⇒D (conventional SAT P assertion).
Although P=NP implies L∈P in the standard structure, the
contrapositive standard-equivalence uses the entire actual
meta-level delayed diagonal and P≠NP; it is not an internal
polynomial reduction from SAT to L. Indeed in standard P≠NP world
SAT is not polynomially many-one reducible to this L. A fixed
L decider cannot be substituted for a SAT solver by ordinary
self-reduction or padding: inactive lengths deliberately erase
all SAT content. Below we derive a genuine obstruction to that
internal implication under credible nonuniform hardness. The
result demonstrates statement-specific independence from P≠NP
alone, not representation-independent conventional P vs NP
independence.

The reverse D⇒D_L is standardly justified by the ordinary
polynomial computable guard followed by actual SAT decision on
active lengths. In full initial cuts with D, one may compose the
native solver with guard preprocessing and constant default NO,
using actual polynomial overhead in the source's *elapsed* and
physical data, not its nominal clock; the new larger unary degree
fits the cut. This is a semantic wrapper argument in such cuts.
To claim a bare-PV or all-U proof of this implication requires
the exact actual wrapper/record transport identity for arbitrary
internal native code, including actual guarded Val and the new
degree field. R3637 does not itself supply that object compiler;
we do not infer bare provability solely from standard reducibility.

If P=NP in standard arithmetic, L is NP and has a fixed standard
P decider. In the ordinary true universal LPV theory one can
prove D_L (and D itself) by choosing an exterior fixed sufficient
degree, the actual legal code, FP physical trace/clock production,
and FP NP witness search on YES by standard search-to-decision.
The universally closed open correctness sentence for these actual
terms is standard true. Actual intrinsic FP function representation
can use A2446/WordFromQueries2446's checked output-query compiler
(`ordinary_queries_formed_word`) with genuine polynomial length
bound, given the ordinary P algorithms. No proof of the standard
algorithm correctness in bare PV follows from P=NP as an external
truth assumption. In the true theory, D_L is provable iff P=NP by
this positive truth-side argument and R3637 standard equivalence.

## 2. Closing the verifier representation interface at actual syntax level

R3637's note left bare intrinsic instantiation conditional on a
supplied formed verifier. The archived actual compiler
`ATG.C2438.tuple_P_formed` (OrdinaryDecision2438.lean) supplies
precisely the missing existential representation theorem:

    inP(tupleLang V) → ∃ c : Code n,
       ∀x, evalCode c x≤1 ∧ (evalCode c x=1 ↔ V x).

This is not an arbitrary FP/Cobham alias: A2438 compiles an actual
ordinary deterministic tuple-input machine with its polynomial
clock into the intrinsic code syntax. ActualVerifier3645 checks
conversion to a **literal OpenFormula n** with standardEval iff
V; constructs a literal guarded SAT verifier `guardedVal3645 c`
(open unary guard code tested on F, conjoined with actual
`valAtom3598` on [a,F]); checks exact standard semantics; and
proves existence of such a formed verifier for any ordinary P
guard on tuples. Also proves existence of the pair of literal
labels for arbitrary two P tuple predicates, useful for R3629
and the actual full pair sentence in R3637.

For our fixed delayed guard define G(F) to be false if F=0,
otherwise g(F.size−1)=1. On actual marked F this is exactly
raw length activity. Parsing the ordinary self-delimiting
canonical tuple, computing size−1 and g, and rejecting malformed
encodings is standard FP by §1. This establishes the ordinary
`inP(tupleLang (fun x=>G(x 0)))` premise externally. The checked
`guardedVal_formed3645` then produces an actual intrinsic formed
verifier R with standard semantics exactly G(F)∧actualVal(F,a).
The resulting `FullNPDecision R` in R3637 is a genuine fixed
literal Form 0, not just an arbitrary external relation name.
The existential actual syntax representation at the level of an
ordinary P algorithm is now justified; we have **not serialized
the specific Ladner native guard machine/code bits or proved
its polynomial runtime in Lean**. The mathematical guard P
proof is external. Equally for GI/PG, polynomial witness
verification gives the ordinary compiler hypotheses, so the
actual formed relation exists without an unverified alias.

In a full cut the actual formed code is interpreted by restriction
of the ambient standard expansion; its universally true standard
meaning transfers by Łoś and FP closure/absoluteness. We may
therefore apply the checked G3614 `closed_sound_UOpen3614` and
R3637 `fullNP_bare_negative` to the actual literal sentence.
This removes the previous *external existential* representation
gap for bare historical nonproof; concrete generated term and
compiler input proof still not emitted in this role. No new
proof synthesis of true-open identities inside bare PV.

## 3. Same-L internal implication would force robust SAT circuit ease

Retain **the original R3637 L**, with active ends B_j and huge
empty gap until G(B_j)=2^(2^B_j). In §1 choose a sufficiently
large fixed a for actual early-active solver cost. Define for
large j the interval of possible anchors

    J_j = [ 2^((B_j+2)^a),  2^(2^floor(B_j/2)) ].

For every fixed integer r≥1, eventually lower(J_j)^r≤upper(J_j),
since r(B_j+2)^a≤2^floor(B_j/2). Thus these intervals are
robust in the standard Fortnow–Santhanam polynomial-window
sense. Any selected unbounded sequence m_i∈J_{j_i}, with
j_i→∞, has exactly the same D_L full principal-cut property:
prior active lengths≤B_j have solver time poly(m_i), and for
each fixed k, m_i^k≤2^(k·2^floor(B_j/2))<2^(2^B_j) eventually.
Therefore no active length after B_j enters the cut. All actual
histories and witnesses fit exactly as before. No hardness
assumption on SAT circuit density is needed for this positivity.

Suppose U_b proves D_L→D. Each of these cuts would model D.
By the actual full principal cut necessity argument of R1458/
ROOT1679: for any fixed b, every ambient raw F of length≤m^b
is represented. Its genuine SAT truth is absolute, and its
actual E,d terminal record is in the cut. The ambient arithmetic
has an internal finite set of all such F and a maximum actual
first elapsed time, attained by some F* from that very set.
Since its actual record is in the cut, this maximum is bounded
by m^c for one exterior c; the represented code itself has
size≤m^e. **No collection/saturation inside the cut is needed**.
Łoś then yields on ultrafilter-many standard coordinates a
possibly nonuniform code E_i correctly deciding every raw F
of length≤m_i^b, actual elapsed≤m_i^c. Hardwire that code and
use a standard polynomial-overhead universal simulation to
build a circuit deciding all these F, e.g. by a padded length
field, at cost polynomial in m_i. All actual prefix-SAT
self-reduction queries for a fixed NP search relation of inputs
length m_i fit some such fixed b (standard witness-preserving
Cook/encoding). Compose the decision circuit to obtain actual
witness search circuits. No uniform code selection claimed.

Because the choice of the anchor sequence in J_j was arbitrary,
this implies **one fixed polynomial bound eventually over all
m in these intervals**, for SAT decision at length m (and
separately for each fixed polynomially related SAT window or
fixed NP witness problem). If not, for successive i choose
m_i in a sufficiently late interval with no circuit ≤m_i^i
for the intended window (or search relation). Every bounded
initial collection of intervals is finite, so one may force
j_i→∞. The cut along that sequence has D_L, so by implication
D. The maximum argument supplies a fixed circuit exponent at
ultrafilter-many indices, contradicting the selected growing
lower bounds. This is a **necessary computational consequence**
of a hypothetical proof, under P≠NP: robust SAT∈P/poly on the
explicit gap intervals, and robust nonuniform witness search.
It is not a uniform r.o.P simulation, does not imply P=NP, and
P≠NP alone does not exclude it. Standard PH noncollapse alone
also does not exclude robust ease at arbitrary disjoint intervals.
See Fortnow–Santhanam [Robust Simulations and Significant
Separations](https://arxiv.org/abs/1012.2034) for robust windows.

Under ordinary a.e. **nonuniform** OWF security, this cannot
hold (indeed ROOT1679 already excludes D in EVERY principal
full polynomial cut with infinite base). Apply the preceding
window solver at length m_i to inversion on seeds of length
m_i, enlarging b once to pay all actual raw Cook-prefix queries.
The resulting ordinary polynomial-size circuit family inverts
on every image at infinitely many m_i, contradicting eventual
negligible nonuniform success. Any many-to-one preimage suffices.
Ordinary uniform PPT-only security does not suffice for this
argument because the internal E_i may yield nonuniform advice.
Thus for the **same original L**, these principal cuts have
D_L∧¬D under the standard nonuniform OWF premise. Consequently
D_L→D, and the standard biconditional D_L↔D, cannot be proved
in U_b or the compatible bare historical PV (conditional syntax
transfer closed in §2). The negative implication itself is
standardly false since D_L↔D holds in ℕ, hence the implication
is a further conditional independent statement. More generally
robust SAT circuit exclusion at these intervals suffices, e.g.
a.e. circuit-hard NP language. This obstruction is substantial
for representation invariance, but the underlying principal-cut
nonuniform OWF exclusion is prior ROOT1679, not new.

## 4. Alternate hard-length-aligned guard under NP⊄P/poly

A separate explicitly modified Ladner language L_hard gives a
countermodel to its internal P-decision⇒SAT-P implication under
the recognized premise NP⊄P/poly alone (hence under PH
noncollapse by Karp–Lipton). This is NOT the same L as R3637,
and does not assure L_hard∉P if P≠NP but NP⊆P/poly.

Keep the exact active SAT phases and clocked M_j decider
diagonalization of R3637. In empty phase j after active boundary
B_j, add a second independently capped search task. In addition
to eventual frozen mismatch for polynomial reduction f_j, seek
an integer d_j satisfying:

    d_j > 2^((B_j+2)^a),
    every Boolean circuit of size ≤d_j^j on d_j raw input bits
    differs from actual historical raw SAT on some input.

The circuit test is a literal finite exhaustive computation:
enumerate all circuits of the stated finite size bound (fixed
finite Boolean gate basis and explicit gate/wire encoding), for
each exhaustively compare all raw inputs against actual SAT
truth. Yes/NO outputs for malformed raw formulas are included.
The test need not be efficient; the whole search is physically
truncated to ≤t universal computation steps at each guard stage.
We may enumerate candidate d in increasing order, testing the
lower threshold by binary length/multiplication, never requiring
an unbounded search inside one guard stage. Under NP⊄P/poly,
actual raw SAT itself has no polynomial circuit bound (it is
NP-complete by polynomial reductions; variable output lengths
can be covered by a polynomial-size list of circuits). For every
fixed j and lower cutoff there is a harder length with the
stated bound, otherwise finitely many exceptions could be
hardwired. Every candidate finite test halts, so this exhaustive
search eventually discovers such a d_j if the empty phase were
infinite. Store the found d_j as an ordinary binary number; the
bounded search physically paid for producing it. Retain the
frozen reduction mismatch when found, independent of the circuit
search. The empty phase ends ONLY when both searches have
succeeded AND current stage t>d_j^j (may require original
minimum gap in addition). Compare the latter symbolically via
clipped repeated multiplication, never allocate an enormous
array; j≤t and all comparisons can be capped at t. Record
these data until switch; no future active length≤d_j^j.
Both capped tasks have fixed polynomial combined overhead per
stage; each begins with finite prefix/state data as in §1.
Reduction mismatch search still eventually succeeds in any
infinite empty phase (then language finite). Thus under
NP⊄P/poly every active and empty phase finishes. The usual
decider/reduction diagonals persist and L_hard is NP-intermediate.
If NP⊆P/poly the hard-length search may stall; no claim to
R3637's P≠NP-only intermediate conclusion for this variant.

Take the actual hard lengths d_j as cut anchors. For any fixed
k and j≥k, every active n≤d_j^k belongs to a phase at n≤B_j;
the later active phase cannot start until after d_j^j. Early
active brute time≤2^{C(B_j+2)^a}≤d_j^C, and inactive guard time
poly(n). All actual L_hard full histories, clipped clocks and
witnesses are in the principal cut as in §1, so D_Lhard holds.
If ordinary D held there, the same ambient *attained maximum*
argument from §3 with raw length d_j would supply SAT circuits
of size≤d_j^C for one fixed exterior C on ultrafilter-many j.
But each selected d_j is hard against size≤d_j^j, j→∞. This
contradicts the exact chosen hard-length property. Hence the
very same cut satisfies D_Lhard∧¬D, proving nonproof of the
internal implication and biconditional under NP⊄P/poly. This
uses no appeal to saturation/overspill or uniform circuit
hardness at arbitrary original R3637 gap anchors. It uses the
alternate guard's deliberate alignment and is not a conventional
D independence theorem. Standard truth D_Lhard↔D follows
already under this premise since both are standard false
(if P=NP, L_hard is still NP and hence in P, regardless of
whether construction stalls; no equivalence claimed in the
unresolved P≠NP and NP⊆P/poly regime).

This variant aligns the hard-length condition directly with the
physical cutoff, without guessing that NP⊄P/poly implies
hardness at the original R3637 anchor sequence. The finite-span
standard truth result is an external proof and separate
specified ordinary FP guard; the actual formed verifier existence
is covered by §2 given this guard's ordinary P algorithm.

## 5. Prior art, novelty and checked scope

Primary Richard Ladner, [On the Structure of Polynomial Time
Reducibility](https://doi.org/10.1145/321864.321877) (JACM 1975),
is the classical delayed diagonalization method and NP-intermediate
existence theorem. Sazonov's weak-arithmetic SAT acceptance and
polynomial optimality work (see [MFCS 1980](https://cgi.csc.liv.ac.uk/~sazonov/papers/MFCS80.pdf)),
C1118 exact full-cut growth arguments and ROOT1679 principal-cut
nonuniform OWF obstruction are substantive prior mechanisms.
R3637 deliberately modified the Ladner schedule to get physical
runtime cut closure; the standard degree-theoretic NP-intermediate
result by itself is not the new conclusion. Searches for Ladner,
NP-intermediate, bounded arithmetic and independence did not
locate a primary source stating this exact full physical decision
conditional independence combination; search incompleteness
means NO established novelty or priority claim. Existing work on
p-time nonproof, unary hard languages, oracle separations,
nonuniform circuit upper/lower bounds, and proof complexity
is broader and cannot safely be excluded by keyword screening.
Fortnow–Santhanam robust theory and classical Cook/time-to-circuit
simulation underlie the new implication consequence, not newly
proved in this role. Goldreich, [Foundations of Cryptography I,
Ch.2](https://doi.org/10.1017/CBO9780511546891.003) supplies the
standard nonuniform OWF context; Karp–Lipton,
[Some Connections Between Nonuniform and Uniform Complexity
Classes](https://doi.org/10.1145/800141.804678), the PH implication.

ActualVerifier3645 four clean Lean checks verify actual formed
representation and guarded historical Val via A2438/G3598.
AlignedGap3645 four clean arithmetic endpoints verify robust
interval comparison, safe anchor power, and the old-active/early
cost inequality for deliberately aligned hard lengths. Two
axiom-free checks; all others ordinary Lean axioms, no sorryAx
(harmless style lint in ActualVerifier). The mathematical
Ladner/SAT/hardness/ultrapower proofs and ordinary guard runtime
are external. Native controls enumerate a small actual raw SAT
truth table and every size≤1 gate candidate for a fixed basis,
plus symbolic robust/aligned gap comparisons. These finite checks
are not the asymptotic lower bound or full guard implementation.
No public push. Conventional P vs NP independence remains open.

### Reverse implication, exact external ordinary-U interface

For clarity the D→D_L direction admits the following ordinary
LPV proof transport (still not a new serialized historical
native compiler/Lean syntax derivation). Use a fixed native
preprocessor for the FP guard g(|F|). It can simulate that fixed
standard polynomial-time computation on its own work area,
then erase every visited work cell, rewind all work heads to
origin and input head to left sentinel; maintain an explicit
visited-span boundary during processing if needed. This is a
fixed finite ordinary native procedure with polynomial time in
raw input length. On inactive raw F, terminate NO. On active,
reset to the actual native blank initial configuration (all five
work tapes blank/head0, input left sentinel), then enter the
source E. Construct the target transition table by a fixed
preprocessor state block followed by the source's relabeled
actual rows; map its two terminal destinations to target YES/NO,
keep each source action unchanged, and use the relocated source
initial state as the preprocessor handoff. Canonical rank width,
source parsing and destination re-encoding are all computable
in polynomial explicit code length; invalid source codes can
use a fixed dummy. The preprocessor itself is just one fixed
native program chosen by the ordinary compiler, not a future
query to E. Thus relative to real active source execution the
target elapsed is t plus the fixed polynomial preprocessing
elapsed p(n), with no simulation of the nominal cap.

Given an accepted source physical firstRecord, a standard FP
converter simulates the actual preprocessor, takes its physical
prefix, appends the source row sequence with state-index offset
and time shift, reconstructs all tape/head fields in the target
(t+p+1) rectangle and the exact new rank word, including zero
cells outside the source's old width. The preprocessor ends
with literal blank/head initialization, so the chronological
splice is exact. The target's two terminal signs match the
source. This conversion is polynomial in supplied actual code,
F, source physical record and degree carrier, not in the
possibly enormous nominal clock. If p(n)≤(n+2)^c and original
elapsed t≤(n+2)^d, then t+p(n)≤(n+2)^(d+c+1). The new degree
carrier of length d+c+1 is obtained by a fixed additive carrier
operation and actual clipped clock synthesized in that degree
and target *actual elapsed*. On inactive input, the target
physical NO record is generated directly from the preprocessor,
with this same new degree. For oversized old witness challenge
use old Val-width bound (then the witness is invalid) and obtain
source record using a legal dummy challenge. Source YES witness
is also a V_L witness when guard active; source NO challenge
exclusion transfers unchanged. Unmarked raw word uses the
usual vacuous guard and real leading legality.

In standard arithmetic these are exact universally true open
implications relating an accepted actual source record and the
FP outputs to the accepted target conditional record, plus
leading legality and inactive branch. Hence in ordinary true
universal FP word theory (all these actual FP functions as
symbols) the usual open-law transfer and elementary existential
instantiation give D→D_L. The intrinsic analog uses the
archived A2446 actual formed word representation theorem for
FP output functions (ordinary length/bit queries and physically
polynomial output cap), plus A2438 actual Boolean/guard compiler;
we have not instantiated or kernel-checked the arbitrary
source wrapper's full record law in this role. In the full
initial cuts it also follows directly by closure and ambient
truth as discussed earlier. This is not a proof of the opposite
D_L→D, and not a bare historical derivation of this direction.
The actual trace splice/native compiler implementation, if one
wants fully serialized intrinsic proof transport, remains a
separate implementation task.
