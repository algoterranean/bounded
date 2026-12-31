# R3541 — Isolated compact witness lengths suffice for actual classical negative-D nonproof

## Main conditional theorem (external)

This is a direct standard Herbrand counterplay for the *actual*
original conventional SAT decision sentence in the arbitrary
formed true universal-open language UOpen, now supported by
G3534's exact flat matrix theorem. No added marker, BRCP,
PaidEscape, modified SAT target, or projected reply. The
additional upper-bound hypothesis below is **not consensus**.
It is a finite-chain condition on isolated good lengths of one
fixed compact witness language; it does not assume a uniformly
fast SAT solver or a full interval of good ordinary SAT lengths.
No claim that it follows from P≠NP or ordinary one-way functions,
or that its strict weakness relative to all earlier premises is
established.

For a fixed explicit compact lexicographic-witness-bit language J
defined in §1, suppose there is one fixed deterministic algorithm A
running in time 2^{m^a} for a standard constant a and all input
lengths m. Define a **good length** m if A correctly decides J
on EVERY m-bit input. It may be completely wrong on other
lengths. Assume the following property of its good-length set:

    For every fixed integers r,k≥1, arbitrarily large m1 occur
    in a chain of r good lengths
        m1 < ... < mr,
        m_(i+1) ≥ (m_i+2)^k,
        mr ≤ 2^{sqrt(m1)}.

No effective algorithm for finding these lengths is required.
No correctness on lengths strictly between the chosen lengths
is required. The chains may be arbitrarily far apart. The
upper endpoint can be generalized to 2^{o(m1)} along witnessing
chains; we use sqrt(m1) for explicit slack. A standard sufficient
but stronger condition is deterministic EXP decidability of J
at all lengths, e.g. a suitable two-quantifier exponential
hierarchy collapse. Bare EXP=NEXP does NOT by itself supply the
lex-min bit predicate. We do not assert that infinitely many
isolated good lengths alone (without this chain geometry) suffice.

**Theorem.** Under the stated finite-chain hypothesis, UOpen
does not prove the negation of the actual original conventional
BinaryTDec. Thus under P≠NP *as well*, BinaryTDec and its
negation are both unprovable in UOpen (and in bare PV₁ whenever
its proof interpretation lies in that same true universal-open
language). This is the actual ordinary machine statement, not
fixed exterior degree or positive-only O. It is external proof
theory; no new PA-model machine theorem or formal Lean
independence proof.

## 1. The fixed compact language J

Fix a standard universal generator interpreter. A compact
query of exactly m bits contains self-delimiting finite program
description p, compact parameter x, a query type and binary
bit address j, followed by arbitrary padding zeroes. Reject
malformed payload. Run p(x) for at most 2^{floor(m/C0)}
ordinary machine steps for fixed sufficiently large C0≥8.
The cutoff is part of the fixed verifier, not chosen per
instance from an unbounded exponent. If it does not return a
raw marked historical CNF, return the default negative label.
If it returns a legal raw formula F, determine its canonical
assignment width from its actual unary-name grammar, and use
actual RawParser/Val with exact marked assignment convention.
Malformed raw F has no valid assignment (empty conjunction
has the unique width-zero marked assignment). The fixed J
on types is:

* Exists: F has a genuine Val assignment.
* Bit(j): the lexicographically first genuine marked Val
  assignment of the exact standard width has bit j set,
  returning 0 if no such assignment or address out of width.

A width computable by one generator replay can be supplied
when making bit queries; no width existential outside the
verifier required. For the theoretical J, this is a fixed
standard language in the two-alternation exponential class:
an existential exponentially long actual witness w followed
by a universal exponentially long v, with the ordinary
exponential-time matrix checking Val(w), specified bit and
no lex-smaller Val(v). Existence is the simpler one-alternation
case. The generator and raw parser run within fixed
2^{O(m)} time and every legitimate witness width ≤raw
description size ≤2^{floor(m/C0)}; all address bit lengths
fit floor(m/C0)+O(1). The intentionally small 1/C0 exponent
leaves room for self-delimiting descriptors and padding at
the SAME good length. For ordinary uniformly EXP-decidable
J the finite-chain hypothesis holds automatically. EXP=NEXP
alone need not deterministically recover a lex witness:
asking the decision oracle with a whole exponential-size
prefix shifts the scale by another exponential. This is the
explicit search issue noted already in L2014 and G3414.

The compact input language is fixed *before* a proof, a
source program, or decoder A is chosen. It can interpret
arbitrary generator code, so no definitional self-reference
in the exponent or in correctness of J. This is not a new
SAT language for the independence target: J is only the
ordinary standard-time tool used in the counterplay.

## 2. Exact proof source after G3534

G3534 MatrixTrue3534 + NormalizeTrue3534 + FlatMatrix3534 proves
in every UOpen model that original BinaryTDec is equivalent
to an actual formed open matrix:

    exists (E,u,q_carrier,b_carrier,R)
    forall (F,w)
    exists (t,q,b,n,Z,K,a)
        Q_flat(E,u,q_carrier,b_carrier,R,F,w,t,q,b,n,Z,K,a).

Here the numbers are represented in the *actual* canonical
length model; **degree d=|u|**, not binary numeric d of
R3533. Legal source static q/b/rank fields are real, not a
semantic promise. Replies include complete actual
first-terminal history Z, actual clipped clock K and actual
Val witness a, not a compressed proof. The physical clock
has (d+1)(t+1)+1 bits. Unmarked/oversized challenge
guards admit the exact dummy replies of G3534; legal marked
malformed CNF must receive correct NO. UOpen equivalent
provability follows by classical completeness. Bare PV₁
equivalence is not assumed, but a proof in the weaker true
open-compatible language would also be a UOpen proof.

If UOpen had a proof of original negative D, instantiate
the five leading universals in the negation of this flat
formula. Herbrand's theorem (universal theory, open
matrix; standard finite student-teacher flattening with
fresh universal reply constants) supplies a fixed finite
number r of actual formed FP challenger terms W_i,
taking legal source parameters and earlier full reply tuples
and outputting the next literal F,w. For every actual
choice of standard parameters there must be a failed
reply within r rounds. All constants, term exponents and
the proof are fixed before choosing the lengths. This
follows from Herbrand for the genuine G3534 flat open
syntax, not an assumption of one-round witness extraction
or arbitrary bounded formula evaluation. We use this
ordinary classical finite-round consequence; no S₂¹
polynomial-round claim.

## 3. Construction using only r isolated good compact lengths

Fix r,W and A. A fixed native template P takes as hardwired
data a compact schedule (m1,...,mr) and binary integer d.
Choose k large enough below. Select a good chain from the
hypothesis with m1 sufficiently large, and put

    L = floor(m1/C),   d = 2^L,

where C is a sufficiently large fixed constant depending
on W and ordinary compiler costs. Store binary d in the
template, but during the proof dialogue materialize the
canonical actual carrier u of d bits. The whole schedule
takes at most O(r sqrt(m1)) binary bits, and d takes L+1.
Use ordinary self-specialization: a fixed code constructor
G(p,schedule,d) produces the actual dense native table
executing fixed p with these data. The template p receives
its own literal program text label and can reconstruct
G(label,schedule,d) in poly(m1) standard time, without
running the reconstructed table. Fixed p is chosen once;
literal code E is G(p,schedule,d). Standard hardwiring and
dense native (constant 972 rows per live state) generation
cost polynomial in compact data lengths, as in R3533 actual
loader and earlier ROOT2855. No hidden witness table in
E and no recursion to discover its own code. The five leading
flat legality fields are obtained by actual FP static
header/rank construction from E and the canonical carrier.
They fit polynomial physical lengths and are reproduced
identically in every subexecution.

Define E on arbitrary raw input F by **first-match source
replay**. Compute W_1 from the actual parameters. At stage i,
using genuine earlier full reply packets, obtain raw challenge
F_i,w_i. Guard-trivial queries get their literal dummy fields.
For marked F_i, if this is a first occurrence, use A as follows.
The compact generator P_i regenerates the same E, all leading
fields, u, then the previous actual first-match subexecutions
and their full actual first-terminal/clock/assignment packets;
after computing W_i it outputs precisely F_i and STOPS
before running stage i's lex-bit solver. The generator
description is a fixed interpreter with stage index and
the compact schedule/d as data. It does not contain an
actual F_i or a subsequent response. This is crucial:
no self-call requires knowing the stage-i answer to produce
its own query.

Call the fixed J evaluator A on queries describing this P_i
and the same data, padded to precisely m_i bits. All calls
at stage i use that ONE good length, even every bit-address
query. If Exists false, return correct NO. If true, evaluate
all bit addresses of the actual assignment width (computed
from the already generated F_i), reconstruct the exact
marked assignment a_i. Check actual Val as a sanity check;
correctness of J at m_i ensures this is a genuine witness.
If external input F=F_i, return the resulting actual YES/NO
sign and terminate. E may retain the canonical witness
internally, but the final firstRecord is the genuine
decision-machine trace; separate witness field is reconstructed
by the same deterministic stage computation.

If F differs and E must continue replay, regenerate the exact
actual execution of E on F_i and its first-terminal trace,
clock and separate Val witness. This recursive subexecution
ends at F_i's FIRST matching stage. It does not recursively
generate its own final receipt after its own input matches.
All nested calls needed by a stage i query generator are
strictly earlier first-match stages j<i. When F_i repeats an
earlier raw F, reuse that actual earlier execution and
assignment, with the same correct sign; a new submitted
Val challenge cannot invalidate a correct NO on UNSAT or a
correct YES with retained witness. This is the real
first-match recursion of ROOT2855; no proof term regards
a hypothetical branch trace as real. Off-list F can default
to NO after r stages; global SAT correctness of this E is
neither required nor asserted.

## 4. Resource accounting and noncircularity

At stage 1, physical u regeneration, standard formed W and
legal parameter fields cost poly(d+|E|), at most 2^{O(L)}.
By choosing C sufficiently large this fits the fixed
generator budget 2^{floor(m1/C0)} including raw compiler
overhead. The descriptors of the fixed p,W,A and stage
number are constant length; schedule/d have compact
length L+1+O(r sqrt m1). Their self-delimiting encoding and
address fields therefore fit m_i for every i (enlarge C,
choose large m1, address length ≤m_i/C0+O(1)).
The dense e itself is *not* placed into this compact
descriptor; the fixed generator rebuilds it using the
literal compiler. This is why schedule advice does not
cause a circular code-length bound.

When the generator for stage i is valid, F_i length at most
2^{floor(m_i/C0)}. A at m_i takes 2^{m_i^a} time per query;
at most 2^{O(m_i)} bit queries and fixed polynomial
reconstruction/validation/native simulation overhead.
Hence one stage and all actual first-match replays up
through it (fixed r) cost at most 2^{m_i^B} for a fixed
standard B enlarged once for all constants, including
literal receipt construction, which is polynomial in
actual elapsed, input lengths, d and code length. The
actual old clock has d+1 rows of t+1 bits, so it is paid:
d=2^L with L≤m1≤m_i. No response uses a short descriptor
instead of the actual history. The next W evaluation
and generator replay are also dominated by this bound
after a further fixed enlargement B.

Select k>B+2 before choosing the chain. With
m_(i+1)≥(m_i+2)^k, the entire previous-stage actual
regeneration, source query and compiler fit the next
generator cutoff 2^{floor(m_(i+1)/C0)}. This closes the
induction, no dependence of B on m_i or on E's dynamically
chosen schedule. The only recursive source executions
used in generating F_i stop earlier than i. Each stage i
lex computation uses correct A at m_i independently.
Uniform code constructor and template remain fixed as
m1→infinity; fixed O(r) recursion overhead absorbed in B.

Finally m_r≤2^{sqrt(m1)} gives m_r^B≤2^{B sqrt(m1)}
<2^{floor(m1/C)}=d for large m1. Every actual terminal
elapsed t in the finite actual W dialogue is then ≤
2^{m_r^B}≤2^d≤(n+2)^d, for every actual input size n≥0.
Thus actual clipped clock exists. All genuine packets pass
the actual Q_flat signed checker with the correct sign,
genuine full firstRecord and actual marked witness on
YES, independent of the submitted w. This contradicts
the extracted finite true source. The standard truth
scenario P≠NP makes D false in N, giving both-sided
nonproof by soundness.

## 5. Compare prior art and precise limits

* ROOT2847/C1118 already proves QP and every fixed iterated
  logarithmic-quasipolynomial global SAT time upper case,
  indeed full-cut variants stronger than the finite-round
  result. We do NOT re-claim it. A uniformly total slow
  SAT solver with the appropriate finite growth criterion
  suffices, but no credible ordinary premise implies it.
* ROOT2855/A2854 uses a universal exponential-time verifier
  plus generalized easy-witness circuit upper bounds to
  construct the earlier-index first-match replay. The new
  component here is an alternative **isolated compact J
  good-length hypothesis** and a direct actual G3534
  proof-source use. It needs only one compact lex-bit
  evaluator correct at finitely many selected sizes per
  finite source, not a global SAT time upper, P/poly
  witness circuit bound or all good lengths in the
  intervening range. L2014 earlier gives lex-bit
  Σ₂^E upper collapse for a unary-generated SAT witness
  search; G3414 adds nonadaptive NP search derandomization
  to EXP=NEXP for stronger S₂¹. No claiming priority or
  strict relation between these nonconsensus hypotheses.
* Unlike R1458/full-cut robust ordinary SAT windows,
  correctness here is on isolated lengths of the one
  compact universal generator question J, not all
  raw SAT inputs through m_i. It is proof-specific via
  P_i and its schedule; it does not produce a globally
  correct standard SAT solver E. A mere cofinal set of
  correct J lengths can have gaps too enormous for this
  argument (m_r^B could exceed d). The stated finite
  chain property captures exactly this extra need,
  and we do not claim it necessary for every proof.
* Primary Murray–Williams,
  [Circuit Lower Bounds for Nondeterministic Quasi-Polytime: An Easy Witness Lemma for NP and NQP](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf)
  (easy-witness bound) and Carmosino–Grosser,
  [ECCC TR25-045](https://eccc.weizmann.ac.il/report/2025/045/)
  (teacher circuit and round elimination, distinct supplied
  proof interface), discussed in prior ROOT2855. We use
  neither as an unproved shortcut to deterministic
  witness-bit decidability. Chen–Jin–Santhanam–Williams
  arXiv:2203.14379 (Theorem5.5) ordinary per-algorithm
  constructive refuters do not imply a uniform proof
  source with variable internal degree. The assumption
  here is an upper/correctness hypothesis, not a claimed
  consequence of standard hardness or cryptographic
  conjectures. Ordinary P≠NP alone remains unresolved.
* G3325's positive-only O timeout refuter uses a much
  easier witness-enumerator trick: submitted w is already
  a genuine assignment, so fixed O can recover it by
  replaying the corresponding FP producer. That does not
  certify timely NO when no valid w is submitted, and
  its implication to ordinary D needs actual capped
  negative-history construction in the same weak theory.
  PA-only equivalence cannot transfer an arbitrary UOpen
  proof. This route works directly on the actual two-sided
  flattened D, with its real NO and YES packets, under
  the explicit nonconsensus compact correctness premise.

No progress toward a credible standard-hardness-only
condition is claimed. This is a more focused sufficient
upper premise rather than a solution. Its technical
gain is avoiding an all-input SAT window and allowing
isolated compact correctness at finite proof-specific
scales, with literal code/reply fields retained.

## Verification scope

Stage3541.lean checks exact monotone exponent inequalities,
separated stage capacity, and literal clock pay (if every
actual stage runtime ≤2^{m^B} with final m≤2^h and hB≤L,
then t≤(n+2)^{2^L}); four clean pinned Lean 4.26.0 outputs,
two axiom-free, no sorryAx. It does not kernel-check the
external Herbrand theorem, arbitrary source compiler, or
truth of the nonconsensus good-length premise. Finite
controls check actual raw historical Val on seven raw formulas
(189 raw bits), padded J fixture at isolated lengths
512/1024/2048: 51 actual checks/queries, 21 exists queries,
18 reconstructed lex assignments, 3 correct negatives,
and deliberately incorrect off-menu responses demonstrating
no reliance on the gap lengths. Here explicit raw fixtures
are supplied as paid data, not a general succinct evaluator
or native machine self-replay proof. Additional 47 sparse
symbolic schedule-pay examples track logarithms only and
never allocate astronomical degrees/clock histories.
