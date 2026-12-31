# R3565 — PH-infinite positive oracle calibration and ordinary transfer limits

## Result, scope and ordinary question

There is a single oracle O simultaneously satisfying:

* PH^O has infinitely many strict levels;
* forward one-way permutations are secure even against exponential
  time and exponential advice (eventual exponentially small
  success, for fixed positive exponents as in R3549);
* every ordinary exponentially bounded nondeterministic O-search
  verifier has a deterministic EXP^O witness finder;
* the **explicit charged-query oracle-gate SAT formulation** D^O
  of R3549/ROOT1407 is independent of the true universal-open
  theory of the ordinary FP^O word structure.

This is R3549's positive oracle extended by an independent
random-bit channel. The new issue is PH noncollapse: the
padded-service's **base-query length dependency bound** makes the
Rossman–Servedio–Tan random-oracle circuit argument applicable
even in the presence of this dependent search service. Neither
a generic random-oracle independence theorem nor the assertion
that a dependent service is "independent random advice" is valid.

By contrast ROOT3559's exponentially OWF-secure opposite oracle
has U^O⊢¬D^O but necessarily collapses PH. The pair does not place
both proof statuses under PH noncollapse. It does establish that
PH noncollapse plus exponential OWF security is compatible with
the positive oracle-game independence side, so the added PH
condition is not automatically incompatible with the search
service route. The ordinary negative-D theorem under those
credible lower-bound assumptions remains open in this project.
The following is a calibration and a precise transfer barrier,
not a new ordinary independence result or an exotic sufficient
assumption offered as consensus.

## 1. Oracle definition and physical length locality

Take independent random permutations P_l on {0,1}^l for all
l≥1, and independently a uniform random bit table A indexed by
all binary words. Use distinct explicit oracle prefixes: 00 for
well-formed forward bit queries to P_l, 01w for A(w), and 1 for
the service channel. Malformed requests return zero. (This is a
constant prefix change of R3549.) Time for writing each query
is charged by its actual physical bit length, including prefixes.

The service remains R3549's canonical long-padded bounded
existence / lex-min witness bit query. A compact self-delimiting
descriptor z of length m specifies verifier p, compact x,
binary width ell≤2^m, query type and bit address. Canonical
query has physical length

    L(m)=2^((m+c0)^2), c0≥4,

and consists of 1||1^m||0||z||0^(L(m)-(2m+2)).
Only canonical requests recognized; service verifies existence
of accepting p^O(x,w) within 2^m **charged steps** on exactly
ell-bit witnesses (and returns lex-min witness bit as requested).
Verifier may query all three channels. All oracle calls in
ANY of the bounded candidate executions have length ≤2^m<L(m).
So existence is defined by well-founded physical query length:
at each length, evaluate all bounded candidates using only
previously defined query answers, designate lex first if any.
No oracle call on an unbounded string is silently unit-cost.

**Local dependence lemma.** A service answer at length L(m)
depends only on base-channel oracle values at physical query
lengths ≤2^m. Proof: all immediate subqueries are within this
cap; a nested service at physical length L(m')≤2^m uses only
queries of length ≤2^{m'}<L(m')≤2^m. By induction on physical
length, every base dependency of every nested execution is
also within the original cap. The bound holds even though
deciding which witness is lex first may require summing an
enormous number of possible executions. It bounds their
query lengths, not their number or external evaluation time.

Now consider any fixed polynomial-time alternating verifier
on unary test input length n=2^r. After increasing one fixed
integer c, every branch uses physical query lengths ≤n^c.
If a service request is accessible, L(m)≤n^c, whence

    (m+c0)^2 ≤ rc.

When r>c, necessarily m<r (else r²≤m²≤rc<r²).
Thus 2^m<n. Every accessible service answer depends on base
queries STRICTLY SHORTER than n, and therefore on A words
of length strictly less than n. No A word of the fresh
length-n block can affect any service answer given to this
verifier. This holds simultaneously for all service queries
on all its alternating branches, not just one execution
path. Noncanonical requests are identically zero and have
no dependency.

This is the key strengthening over an exponential advice union:
for polynomial time at fresh length n, a fixed service answer
can be frozen as a literal constant independently of the
length-n random bit block. For exponential time adversaries
the cap 2^{O(√n)} need NOT be below n; use the separate
R3549 advice-counting argument in §3, not this local lemma.

The numerical exponent inequality and strict nested descent
are checked by four Lean theorems in ShortService3565; the
oracle induction as a mathematical construction is external.

## 2. PH noncollapse via primary RST theorem

Primary reference:
B. Rossman, R. A. Servedio and L.-Y. Tan,
[An Average-Case Depth Hierarchy Theorem for Boolean Circuits](https://arxiv.org/abs/1504.03398)
(FOCS 2015; JACM publication), Thm 1 and §2/Thm 2.
The authors' accompanying [SIGACT News survey](https://www1.cs.columbia.edu/~rocco/Public/sigact15.pdf),
§3.3 and Fact/Depth Hierarchy statements, explicitly describes
the circuit-oracle translation and polylogarithmic bottom
fan-in of the hard family.

Fix k≥2. Use their uniform regular hard formula family
F_N^{k+1} of depth k+1, polynomially many gates and bottom
fan-in polylog(N), with the root orientation giving the
associated language in Σ_k^P relative to the bit oracle
(as in their displayed (10); use complement/orientation
accordingly). Explicit hard bits are A words of length n
in fixed binary index order (N=2^n, standard family padding
if necessary). Define the corresponding oracle language
L_k^O on 1^n by evaluating this formula on that array, rejecting
non-unary inputs. Membership in Σ_k^{P,O} follows by the
standard alternating traversal of its uniformly indexed
gates, each branch index requiring poly(n) bits and bottom
gate evaluated through poly(n) explicit 01-channel queries.
No service used by this upper algorithm. We need only the
subsequence n that are powers of two for the lower argument.

Suppose a candidate Σ_{k-1}^{P,O} machine M is given. Fix its
polynomial branch time exponent c and take large n=2^r,
r>c. Freeze ALL permutation values (independent of A), and
all A bits other than the length-n block. By §1 every
service response accessible to M is determined by these
frozen base values, independently of the remaining block.
The actual unfolded alternating machine now has exactly
the RST circuit translation: a depth-k circuit with
size 2^{poly(n)} and bottom fan-in poly(n), whose variables
are the length-n A bits. To make this explicit, the fixed
Σ_{k-1} quantifier branches have exponentially many
polynomial-bit choices; the final deterministic oracle
test on each tuple unfolds into a decision tree of depth
polynomial n. Express the tree as a DNF or CNF oriented
to merge with the preceding quantifier gate and push
negations into input literals. Every non-length-n base
lookup, every canonical accessible service lookup, and every
malformed lookup may be treated as a fixed Boolean
constant on each branch of this tree. Their addresses
may depend on previous length-n answers; unfolding includes
all such branches before assigning each concrete query its
fixed constant. This avoids treating an adaptive address as
a globally fixed query. The size remains quasipoly(N).
The primary circuit correlation bound states that, for all
large n depending on k,c, such a circuit agrees with the
hard formula on at most 0.9 of the uniform length-n block
(the paper proves substantially stronger parameters).
It is uniform over all the frozen values and thus also over
any previous shorter-block revelation.

For explicit probability sequencing, choose an increasing
infinite sequence n_j=2^{r_j}, each n_j larger than the
maximum actual branch query-length bound on all prior tests,
including the prior target blocks. Start sufficiently large
for the fixed lower-bound threshold. Condition on the
entire independent permutation oracle. Reveal A bits up to
each test's polynomial query bound in sequence. Before
revealing the current block of length n_j it is independent
of everything revealed earlier (including prior service
answers, all of whose base dependencies lie within earlier
physical query bounds). Conditioning additionally on all
other currently relevant A words does not change its
uniform distribution. Thus the probability M agrees with
L_k at this test is at most 0.9 conditional on past
revelations. Each test is determined by the end of its
finite reveal; by iteration probability of agreement on
the first j tests ≤0.9^j. No assertion that the circuits
themselves are independent across tests is needed. Therefore
almost surely this M is not a decider for L_k. Countably
intersect over all fixed machines, clock exponents and
k≥2. This proves the higher strict separations for the full
three-channel oracle. Base P^O≠NP^O additionally follows from
the permutation security in §3 (or the base depth theorem).
We do not claim noncollapse under nonuniform polynomial
advice from this unary separation; advice could trivially
store a unary language's single membership bit per length.

In particular the service may reveal arbitrary exponential
search information on compact input, but a polynomial-time
alternating machine on 1^n cannot use it to inspect the
fresh random word block at physical length n, because the
padding and its *nested* length cap prohibit that.

## 3. OWF security and exact oracle-game status retained

The R3549 security proof extends without alteration of its
quantitative exponent argument. For an adversary on security
length n with time T=2^{δ n}, advice ≤T and fixed random tape,
all accessible service answers are indexed by compact
descriptors of lengths m with (m+c0)^2≤log₂ T. The entire
accessible table therefore has ≤2^{O(√n)} bits. It may encode
information depending on P_n; never condition on its actual
contents. Fix every P_l, l≠n, and fix the entire independent
random bit channel A. For each candidate service table
and fixed advice/program/random tape, the projected inverter
uses only direct forward P_n query exposures; base A and all
other permutations are fixed independently of P_n. Union
over the candidate table values and advices, using exactly
the high-moment tail proof in R3549. In short, with N=2^n,
q≤T and success fraction s(P), sequential exposures yield
E[s(P)^j]≤(j(q+1)/N)^j. Choose j≈εN/(2(q+1)), ε=2^{-δ n},
so tail≤2^{-j}. The union overhead table 2^{O(√n)}
bits is negligible versus the same exponent margin in
R3549. With sufficiently small fixed δ, probability of
some cheating eligible inverter is summable in n;
Borel–Cantelli gives simultaneous eventual exponential
security (decrease exponent to absorb integer rounding
and universal interpreter overhead). This also gives
ordinary relative OWF; inversion via relative NP search
would otherwise yield a polynomial-time inverter if
P^O=NP^O. No computational hardness assumption on the
unrelativized world is used.

For any exponential-time O verifier, the fixed compact
descriptor can encode its actual verifier and input with
polynomial padding in the ordinary input length so the
2^m cap covers actual time and output length. Writing and
asking each canonical service query costs 2^{poly(m)},
and there are at most 2^m bit positions. Thus genuine
EXP^O witness recovery and the compact service premise of
R3549 hold at all compact lengths. All source replay and
clipped clocks in R3549 remain same actual ordinary
charged-query oracle-gate syntax: oracle-circuit SAT is
NP^O-complete; the full first-terminal history contains
actual oracle calls and answers, all checked by FP^O.
The same finite Herbrand counterplay works at its displayed
∃∀∃ signed formula and defeats a hypothetical proof of
¬D^O. The actual standard D^O is false by relative
P^O≠NP^O, so both sides unprovable in that true universal
oracle-word theory. This is not an automatic relativization
of the archived historical non-oracle G3534 Lean syntax.

The two almost-sure events (PH infinite and exponential
advice OWF security) occur simultaneously, by intersection
in the common independent base probability space. Neither
event needs to be conditioned on the dependent service
table. Each base realization uniquely determines the
length-founded service.

## 4. Why this does not yet prove a credible ordinary theorem

The positive oracle construction is compatible with PH
noncollapse and strong one-way security, but these are
not enough to simulate its compact service by an ordinary
deterministic algorithm. The opposite ROOT3559 oracle has
the same strong security and a real finite proof of negative
D^O, but its marker bits encode the verdict of ordinary
EXPTIME^O computations with hardwired inputs, hence
NP^O=EXP^O. It does NOT provide a counterexample to the
claim with PH noncollapse added. Nor do we know a
replacement opposite oracle preserving PH infinite. Merely
using two or more marker bits and allowing any vector
different from the solver's predicted vector would defeat
a finite source only if its validated pointer mechanism
still returns the necessary hidden witnesses. Choosing a
random vector excluding the predicted answer does not
automatically remove computation leakage: e.g. for two
possible fixed predicted vectors the conditioned distributions
are different, and repeated samples may distinguish them.
Actual predictions and oracle assignments may be dependent,
so this observation is an obstacle to a naive PH claim,
not a proof of collapse for every multiblock variant.

There is also a precise logical polarity problem in using
any positive oracle calibration to conclude ordinary nonproof.
A proof of ordinary ¬D in UOpen would remain a proof of
that **ordinary** formula in a true standard oracle
expansion extending the ordinary FP symbols. To derive a
contradiction from U^O⊬¬D^O one would need an exact
universal-theory implication D^O→D (or an actual same-target
proof transport of ordinary ¬D to oracle ¬D^O). The reverse
D→D^O would not suffice. An arbitrary oracle solver
may rely on the witness service and independent random
bits, and eliminating its oracle by a finite evaluation
table would charge its physical code length and all
subqueries. No fixed ordinary code with a common internal
degree results automatically in the nonstandard models.
PH noncollapse and OWF merely lower-bound complexity;
they do not supply this missing oracle-elimination theorem.
Standard arithmetic truth equivalence under P≠NP is not a
provable implication over UOpen.

A second, quantitative barrier to making the service
ordinary: restrict its verifier to be entirely oracle-free.
If one could evaluate its canonical query bits uniformly
in deterministic quasipolynomial time in the physical length
L, then for descriptor length m the evaluation costs

    L^(log L)^b = 2^{(m+c0)^{2b+2}}

for some fixed b. All at most 2^m witness bits can be
retrieved within ordinary EXP in compact length, exactly
an exponential-search upper bound. In particular every
exponentially bounded NEXP verifier can be padded in the
compact data and solved in deterministic EXP by this
same conversion (not a decision-only collapse). This
is a strong nonconsensus premise already discussed in
R3541/R3549 and IKW §4.2; an ordinary deterministic EXP
algorithm in the **physical padded length** could take
double exponential compact time and would not suffice.
Increasing the padding to the brute-force scale removes
the service resource advantage of the finite-source proof.
Neither PH noncollapse nor strong OWF security supplies
the fast ordinary service. This explains why treating
the oracle's long padded access as a harmless ordinary
simulation would silently assume precisely a search upper
bound. No new renamed premise or ordinary proof is
asserted here.

R3557 direct hard-table consequence, with substantial
A2013/ROOT2007 overlap, is likewise a one-way obstruction:
hypothetical negative proof yields no-advice nondeterministic
hard-table generation and then i.o. AM simulation. The
latter is compatible with PH noncollapse (even AM=NP
would yield it), so cannot be inverted using PH noncollapse
alone. Together these results identify the still-missing
nonrelativizing/source-sensitive step rather than add a
different SAT target.

## 5. Verification

ShortService3565: four clean Std Lean principal axiom prints,
two axiom-free. No sorryAx. Exact short-service exponent
comparison and nested physical descent, not formalization of
RST or the probabilistic oracle theorem.
controls.py checks 2,049 arithmetic accessible descriptors,
18,441 nested length inequalities, 98 next descriptor
rejections, 256 toy worlds with identical lower bits but
entirely opposite fresh block, and 512 actual historical raw
Val checks on the bounded toy verifier's output. It does not
materialize the huge oracle padding or claim to simulate the
infinite oracle/concentration proof. Replay uses pinned Lean
and archived ordinary raw checker. No public priority claim.
