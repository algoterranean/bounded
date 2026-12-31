# R3557 — Proof-induced advice-free nondeterministic hard tables

## Main consequence (external classical proof theory)

Let D be the actual original conventional BinaryTDec in G3534's true
universal-open formed language UOpen. The degree remains the **length**
of the actual carrier u, the challenge is the literal raw F plus w,
and a reply has the complete genuine native first-terminal record,
clipped clock and separate Val witness.

If UOpen proves ¬D, there exists ONE uniform no-advice nondeterministic
algorithm B, time poly(2^m) on input 1^m, such that on infinitely many
m it has an accepting output, every accepting output being a full
2^m-bit truth table of an m-input Boolean function requiring
SAT-oracle circuit size > 2^{(log_2 m)^2}. (On other lengths it may
reject all paths or emit easy tables.) In particular, by the
Klivans–van Melkebeek hardness-vs-randomness machinery in
Impagliazzo–Kabanets–Wigderson, every L∈AM has, for each fixed ε>0,
an ordinary nondeterministic 2^{N^ε}-time algorithm correct on ALL
inputs at infinitely many N, **without advice**.

The contrapositive is a recognizable ordinary sufficient premise:
if for some ε>0 AM is not contained in io-NTIME(2^{N^ε}), UOpen
cannot prove ¬D; with P≠NP, D is independent. This premise is NOT a
credible consensus substitute for P≠NP (AM=NP would falsify it).
The positive implication is a useful direct proof-sensitive formulation (see the substantial prior overlap in §4):
a finite actual negative proof would produce nondeterministically
generable hard truth tables with no externally supplied advice.
It does NOT use a collapse premise or a uniform correct SAT decider,
and is not a new ordinary P≠NP independence theorem. No statement
for polynomially many KPT rounds/S₂¹ is inferred.

## 1. Fixed actual source and deliberately incomplete responder

By G3534's checked normalized_flat_D_equiv, the actual sentence
over UOpen is equivalent to

    ∃(E,u,q0carrier,b0carrier,R) ∀(F,w) ∃(t,q,b,n,Z,K,a)
          Q_flat(E,u,q0carrier,b0carrier,R,F,w,t,q,b,n,Z,K,a).

Legal source code/rank fields, d=|u|≥1, real raw grammar, challenge
guard, native firstRecord/clock and Val remain exactly as in G3534.
Classical Herbrand for a universal theory and this open matrix gives
from hypothetical ¬D proof one finite r and fixed formed FP challenger
terms W_i. For every standard legal parameter tuple, these terms
force at least one failed reply against any actual supplied reply
sequence. The source includes full earlier reply fields; a compressed
description is not substituted for them.

We adapt R3541's actual first-match specialization and R3549's
enumeration, but deliberately **do not assume** the enumerator is
correct. Choose initial m1=2^p, integer p→∞, and let

    l_1=p,   l_(i+1)=K*l_i²,   m_i=2^l_i,
    h_i=2^{l_i²},   d=2^{floor(m1/C0)}.

Here K,C0 are exterior constants to be fixed. Hardness threshold h_i
is quasipolynomial in the m_i input bits of a witness table. The
actual source E is the same fixed self-specializing native first-match
program family as in R3541. Its hardwired data are a fixed source
label, compact (p, schedule, binary d). Actual dense code and all
legal rank/header fields are generated in standard polynomial time
in those compact data, then exactly regenerated in each subexecution.
The program receives its own source label, not the result of an
unbounded self-code search. In particular it materializes the ACTUAL
d-bit degree carrier before applying W_i.

At i, the compact generator replays strictly earlier challenge/reply
steps, stops just after W_i has calculated F_i,w_i, and supplies F_i.
Ignore guard-trivial rounds for the first-match key map (give the
literal dummy replies allowed by G3534); if a later round on the same
raw F is nontrivial, it is its first nontrivial occurrence. If a
nontrivial raw formula repeats an earlier nontrivial occurrence, use
the prior actual execution/receipt, never change its deterministic
sign. For any first nontrivial occurrence, run the following fixed
algorithm instead of an oracle lex-bit solver:

* If the raw CNF is malformed, return NO.
* Compute its actual canonical assignment width a_i by the
  historical raw parser; legal width-zero cases use the exact empty
  assignment. Width is at most |F_i|.
* Enumerate every acyclic ordinary Boolean circuit with SAT gates,
  m_i address bits, one output bit, and size ≤h_i, under a fixed
  conventional binary encoding measuring gates plus query wires
  (equivalently a standard polynomially related size convention).
  SAT gate computes membership of the explicit string of its
  ordered incoming bits in a fixed conventional ordinary SAT
  language; malformed SAT queries reject. Any bounded-size circuit
  has binary encoding length poly(h_i+m_i), including every incoming
  wire and every query arity. No exponentially long oracle string is
  implicit in a gate. SAT-oracle gates are a search space only: all
  are evaluated deterministically by ordinary exhaustive search,
  including its explicit query syntax.
* Evaluate each circuit at the m_i-bit binary addresses 0,...,a_i-1,
  in the fixed table order. Append the actual historical assignment
  marker as required by the old Val. If Val accepts, return YES and
  retain this actual witness. Otherwise, after enumerating the
  entire roster, return NO.

The sign may be wrong when NO! YES always has an actual witness.
Off-list formula may default to NO. No assumption about overall
correctness of E is used. On a repeat, the old first-occurrence
response may be false-negative; we intentionally do not repair it
using the later submitted w. The later challenge can expose that
error. In the signed full Q, YES is justified with separate a,
whereas NO requires the particular challenge w NOT Val; these two
witness roles must not be conflated.

As in R3541, when E on external F does not match a stage, reconstruct
the earlier actual execution of the SAME E on that stage's F_i,
including every actual tape row, terminal time t, complete clipped
clock and separate witness. It stops at its first nontrivial match,
which is earlier than the current stage; it does not need its own
final receipt as an input. Thus recursion ranks strictly decrease
when creating a challenge generator. Any dummy reply is only the
actual false-guard dummy, not a fake trace. Finite recursion depth r
comes from the proof; all source and generator code templates fixed
before p. This is the original ordinary historical native machine
scope and R3541's standard physical source compiler, not an oracle
machine and not object-PV compilation or induction newly proved here.

## 2. Resource slack on the actual receipts

First fix the proof and finite term/compiler parameters. Choose C0
large so that the stage1 generation (including full u of length d,
actual dense code, and legal fields) takes at most 2^{m1/c} for some
fixed c>1. The binary d data themselves have length floor(m1/C0)+1;
other schedule encodings use Σ l_i = O(p^{2^{r-1}}), negligible
compared to m1. This pays fixed self-delimiting label overhead and
the compact native recipe; no entire previous history is hidden in
the recipe. At any stage require |F_i|≤2^{m_i/c}; in particular its
actual width a_i≤2^{m_i}. Address length is m_i even though only the
initial a_i positions are evaluated. Padding to exactly 2^{m_i} bits
below uses zeroes, and addresses outside that prefix are immaterial
to success of the deterministic witness enumerator.

For h_i≥m_i and standard large p, exhaustive enumeration needs at
most 2^{poly(h_i)} time: at most 2^{O(poly(h_i))} circuit encodings,
each evaluated at ≤2^{m_i/c} actual addresses, each gate's explicit
ordinary SAT query of length poly(h_i) decided in 2^{poly(h_i)}
time. Physical witness verification, native simulation and literal
receipt formation add fixed polynomial overhead in actual sizes.
In particular the clipped clock has exactly (d+1)(t+1)+1 bits;
the actual prior history and clock cost is not omitted. Fix C≥1
large enough that total stage/earlier replay and next query-preparation
time (including native compiler constants) is bounded by
2^{h_i^C}, for all large p. This exponent depends on fixed source
and fixed interpreter but can be chosen independently of K: K is
just a numerical schedule constant, arithmetically generated in
polynomial time in compact data (enlarging threshold p pays its
fixed overhead). Recursion depth fixed r does not vary with p.

Choose K>C+2. Then h_i^C=2^{C*l_i²}, whereas m_(i+1)=2^{K*l_i²}.
For all large p, h_i^C<m_(i+1)/c. The next compact generator can
therefore reproduce ALL prior physical histories and apply W without
running its own current witness enumeration, within 2^{m_(i+1)/c}.
This closes the generator size induction without a circular stage
clock. Each m_i a power of two; l_r=K^{2^{r-1}-1}p^{2^{r-1}},
a fixed polynomial in p. Thus C*l_r²=o(2^p)=o(m1), so for all
large p,

    h_r^C < 2^{floor(m1/C0)} = d.
    t ≤ 2^{h_r^C} ≤ 2^d ≤ (|F|+2)^d

for every genuine actual terminal execution used in that dialogue.
The full literal compliant degree/trace/clock is available even
when the sign is wrong. Actual clock construction time and size
were charged above, not merely its exponent comparison.

The five checked Std Lean results in SquareSchedule3557 capture
the exact numerical inequalities, sign-case logic with **separate**
reply validity and challenge validity, and representation roster
exclusion. The asymptotic compiler/resource and Herbrand induction
are the preceding external argument, not a Lean verification of
the entire transformed native code.

## 3. Why a winning proof forces a hard table with no advice

If all supplied Q_flat replies passed, the actual W source would
not win. Therefore at least one nontrivial reply must fail. Legal
static fields, genuine trace, literal clock, and YES with genuine
Val witness are already maintained. Hence there is a NO reply whose
submitted w is now a true actual Val witness. Let i be the first
nontrivial occurrence of THAT raw F. (The violating round may be
later: an invalid initial challenge can be followed by a real
witness for the same NO sign.) The exhaustive roster at i returned
NO, yet F_i is satisfiable. By actual Val validity, malformed F_i
cannot occur in this case.

For every large p there is such an index i≤r. Since r fixed,
some fixed i* occurs for infinitely many p. We do NOT efficiently
identify those p or require choosing i* as advice on input m; the
existential choice of one constant index is part of the ordinary
uniform program B.

B on unary m checks that m is a power of two with exponent l
and that l comes from i*-1 iterations of l↦K*l² starting at a
positive integer p. It recovers the unique p by exact repeated
integer square root and division, rejecting invalid lengths. This
injective arithmetic schedule is why m1 was restricted to powers of
two. B regenerates the complete source E and earlier actual replies,
obtains F_i* and stops before **the current expensive roster**,
rejecting guard-trivial/invalid generation or malformed F. It then
nondeterministically guesses the exact a_i*-bit witness, checks
actual Val with marker, writes its bits followed by zeros to total
length 2^m, and accepts. Run the generator with a fixed explicit
2^{O(m)} cutoff if desired; prior-stage bound ensures no truncation
on the promised good lengths. Every branch takes time poly(2^m),
including output length 2^m. No exponential-to-double-exponential
prefix-query conversion is used.

At the infinitely many selected lengths B has an accepting path.
Every accepted table's first a_i* bits constitute a genuine Val
assignment. If any SAT-oracle circuit ≤2^{(log₂ m)^2} produced that
entire table, its actual address outputs on that prefix would have
been tested in the i* roster, yielding YES. Contradiction. This
holds for every nondeterministically generated witness, not for
only some selected hard one. Padding zeros does not weaken the
lower bound: a circuit for padded output restricts to the exact
Val prefix automatically. SAT-oracle convention is the ordinary
explicit-gate one of IKW, not the historical machine augmented
with oracle gates. Because the hardness threshold eventually
dominates every fixed polynomial, this gives one fixed B and
one infinite hard-length set valid for all exterior polynomial
exponents. Merely taking a different algorithm B_b for each
polynomial exponent would not suffice for this strongest claim.

## 4. Primary hardness-vs-randomness consequence, exact length scope

Source: R. Impagliazzo, V. Kabanets and A. Wigderson, *In Search
of an Easy Witness: Exponential Time versus Probabilistic Polynomial
Time*, JCSS 65(4), 672–694, 2002,
[DOI 10.1016/S0022-0000(02)00024-7](https://doi.org/10.1016/S0022-0000(02)00024-7),
[authors' full manuscript](https://www.cs.sfu.ca/~kabanets/papers/exp_journal.pdf).
Section 2.2 defines nondeterministic generation to require every
accepting output hard. Section 2.4, Thm 11 (BFNW93/KM99) gives a
quick SAT-oracle-circuit pseudorandom generator from a full hard
truth table; Thm 13(2) gives its infinitely-often nondeterministic
AM simulation with advice a(n^ε). Section 4.2, Thm 28 (IT89),
specifically warns that NEXP=EXP can coexist with NEXP search
requiring double exponential time in an oracle. Thms 29–30 give
NEXP search in EXP under NEXP=AM, using small SAT-oracle witness
circuits; that assumption is not needed for the above consequence.
Also their §4.1 after Thm27 notes Buhrman–Homer's
EXP^NP⊆EXP/poly ⇒ EXP^NP=EXP: the all-length R3549 standard
sufficient premise is not a separately established weaker
collapse.

To avoid ambiguity about B's behavior at bad lengths, apply the
local Thm11 generator directly (the same argument as Thm13).
Fix L∈AM and target ε>0. Its verifier's randomness and the SAT
query encoding the ∃Merlin response at input x have lengths
and circuit size at most N^c for a fixed c. In detail, for
fixed x the Boolean map z↦[∃y R(x,y,z)] is a circuit of polynomial
size with one ordinary SAT gate via the actual uniform Cook
encoding of the polynomial verifier. Choose padded generator
output size n=N^C to dominate those sizes, including polynomial
encoding overhead, and ignore unused random bits. Choose η>0
small with Cη<ε/2. Thm11 gives a fixed rational δ∈(0,η) (or
decrease the parameter in its usual integer-rounding formulation)
and constant hardness exponent so that a truth table of
m=⌊n^δ⌋ variables, SAT-oracle circuit hardness m^O(1), supplies
generator seed length at most n^η, fooling the appropriate
size-n SAT-oracle circuits to error ≤1/n. All rounding is
the usual integer input/seed-length rounding of the theorem;
the function floor(N^{Cδ}) eventually increases unboundedly
by steps of at most one, so visits every sufficiently large
integer m, including every selected power-of-two hard length
of B. If using ceilings instead the same fact holds. Thus the
correctness set of N is genuinely infinite: no requirement
that the hard lengths have polynomial density or that they
be found effectively.

On input x of length N, guess and verify an accepting
computation of B at input 1^m, then use its output truth table
to enumerate every short generator seed. Guess Merlin witnesses
for strictly more than half of those seeds (can explicitly
enumerate seeds in fixed order, supply a success flag and
witness, count flags, reject any flagged invalid witness).
For a good m, each accepting B output is hard enough for
the chosen fixed exponent once m large, hence preserves the
AM gap 2/3 versus 1/3 up to 1/n. On yes x there exists an
accepting B branch and successful seed-witness choices;
on no x every accepting B branch is sound. B can fail on
other lengths, which causes no issue for membership in
io-NTIME. Total time bounded by 2^{O(m)} times polynomial
cost plus 2^{n^η}*poly(N), ≤2^{N^ε} for all sufficiently
large N. No advice whatsoever is used. This is the stated
for-each-ε inclusion, not one provably uniform exponent
selection across all ε.

R3549 compact easy-witness failure gave hard witness descriptors
only by existence; generic IKW Lemma17/Thm18 then uses advice
identifying a difficult compact input. The winning-source
hypothesis here generates one of finitely many candidate
descriptors **uniformly**, before solving that candidate. This
is precisely why it permits the fixed stage i* choice and
removes advice. The price is reliance on actual finite
Herbrand source semantics, not arbitrary global witness
failure. No full-length everywhere lower bound, no ordinary
NEXP circuit lower bound (the output family is nondeterministically
generated, not a fixed NEXP language), and no priority claim.

**Substantial earlier internal overlap.** A2013 §3 already proved
that failure of IO-A-US produces an advice-free uniform
multivalued NE hard-truth-table generator, by nondeterministically
guessing an ordinary binary index x (unary generator input n≈2^m),
then verifying and outputting a genuine padded witness. ROOT2007
uses IO-A-US to establish ordinary negative D nonproof, so
contraposition already connects a proof to an analogous Boolean
circuit hardness generator in that prior setting. Moreover
A2013's circuit enumeration argument extends directly to
SAT-oracle circuits with explicit query arities: at
s=2^{(log m+2)^c} the exhaustive gate evaluations and roster
take 2^{poly(s)} time, i.e. E₂(poly(log log n)), which ROOT2007's
slow A dominates. Thus the broad no-advice AM consequence is
available by combining those prior results and IKW; it is not
claimed as independently new. The direct contribution here is
the actual G3534 finite-source derivation with genuine full
record/degree accounting, and a fixed stage whose raw F is
deterministically generated from the unary compact length
rather than an existential guess of the difficult descriptor.
Other prior local uses of IKW/EASY/KM include ROOT2855/A2854,
L2014, R1269, ROOT2039, G3414 and Z2659.

### Optional exact unary-search corollary

The same direct construction may include a second roster at each
first occurrence: every ordinary deterministic program of
description length ≤h_i, simulated on actual unary 1^{m_i} for
≤2^{h_i} steps. Test its first a_i output bits as a marked
assignment if enough bits exist; YES still only on genuine Val.
This adds at most 2^{O(poly(h_i))} time (universal simulation
with explicit cap), so a fixed enlargement C and K preserve all
square-log inequalities. A false NO in the new dialogue means
B's accepted padded tables cannot be computed by ANY such
program, in addition to the SAT-oracle circuit lower bound.
In particular their conditional time-bounded Kolmogorov
description on 1^m exceeds h(m), at that actual simulation
cutoff. This is representation-relative to the fixed universal
interpreter; no unbounded Kolmogorov complexity claim.

Define the fixed deterministic relation R(1^m,v) requiring v of
exact length 2^m and verifying the output property of B:
regenerate that stage's F from unary m (no guessed descriptor),
verify its canonical prefix by actual Val, and check the zero
padding. Off-schedule lengths reject. R is an ordinary unary-input
NE search relation, verifier time poly(2^m). On infinitely many
m it is satisfiable, but no EXP-time selector with poly(m)-bit
nonuniform advice returns any accepted v at those lengths
eventually: for any fixed selector and arbitrary such advice,
hardwire the latter into a program on input 1^m, length poly(m)
and runtime 2^{poly(m)}, both eventually within the actual
h(m), 2^{h(m)} roster. Its output prefix would have triggered
YES. This proves that, under hypothetical negative D proof,
one such unary search relation defeats every EXP/poly selector
on the same infinite hard-length set. Thus the standard
statement that every unary-input exponential-time,
exponential-output NE search verifier has an EXP/poly selector
correct on each sufficiently large satisfiable unary length
would suffice for negative D nonproof. Only unary input
relations are quantified in this sufficient premise, not all
binary compact descriptors; no logical strict separation or
consensus is established. Requiring merely infinitely-often
search success would not suffice by THIS argument, since B may
also have easy positive outputs outside the hard-length set.
The related prior IO-A-US and A2013 argument above is broader
and also gives a hard-generator variant by including programs
in its roster. Here the exact deterministic stage verifier
and genuine actual proof-source derivation are the emphasis.

## 5. Finite native controls, scope

controls.py enumerates a deliberately tiny address-gate roster,
including explicit actual raw Val evaluation of a tiny SAT
oracle gate template. The selected 16-bit parity truth table
is encoded as a raw conjunction of signed units fixing a unique
assignment. No roster table satisfies the actual raw formula;
the actual correct assignment does. A fixed legal old native
one-state NO code has a genuine first-terminal trace and literal
clipped clock. The SAME raw F and SAME actual NO receipt pass
Q on an invalid submitted challenge, fail Q on the true Val
assignment. This concretely checks the signed repeated-query
mechanism with separate challenge/witness roles. It is not
asymptotic circuit hardness, the full Herbrand compiler, or
an actual winning source. Symbolic square-log schedule checks avoid
allocating any giant degree carrier or exponential history.
Replay uses pinned Lean4.26 Std and exact archived native Python
Q. Five fresh Lean principal prints, one axiom-free, no sorryAx.
