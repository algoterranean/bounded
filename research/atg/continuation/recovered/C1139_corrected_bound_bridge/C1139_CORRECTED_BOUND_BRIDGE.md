# Cycle 1139 — corrected conventional decision bridge and advised-EF obstruction

27 December 2026. **Material correction to C1138.** Its
nested-Parikh/circuit-provability bridge survives the present
audit. However, its proposed additional hypothesis H_const
(and H_log), interpreted over *all* Cook–Krajíček Definition
6.7 advised-EF systems, is incompatible with P=NP. The
C1138 P=NP conditional-independence corollary using that broad
hypothesis is therefore vacuous and **withdrawn as a
meaningful independence result**. The revised theorem below
uses the separate standard circuit-lower-bound consistency
problem in bare bounded arithmetic, or a restricted
SAT-specific proof-complexity assumption. Neither of those
has been proved. The user was notified promptly of the
correction during this cycle.

## 1. Why the broad advice hypothesis is vacuous

Read [Cook–Krajíček, Consequences of the Provability of
NP⊆P/poly (2007), Definition 6.7]
(https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf).
An EF/k(n) system there allows **any** fixed open predicate
ϕ(X,Y,Z), fixed polynomial bounds on Y,Z, and a polynomial
time generator of EF proofs of the full disjunction

    ϕ(X,C1(X),Z1) ∨ ϕ(X,C2(X,Z1),Z2) ∨ ...,

with separate Z_i. The advice selects the *least* tautological
nonempty prefix B_{n,i}. An advised proof of A uses EF proof
of B'_{n,i}→A after a simple substitution. Crucially the
individual prefix need not have a short EF proof or be
arithmetic-provable. Their note about the connection to a
proof of ∃Y∀Zϕ is an intended motivation, not a requirement
that every individual disjunct's correctness be provable.

Let Q(X,Z) be any ordinary PV characteristic relation.
Set ϕ(X,Y,Z)=(Y=1)∨Q(X,Z), take one-bit Y and
constant circuits C1=0,C2=1. Then the full two-round
disjunction is trivially EF-provable uniformly in n,
irrespective of Q. If Q is true for every standard X,Z,
the least tautological prefix is the first and its
propositional translation is Q. Hence the broad CK class
is already capable of adjoining any fixed true
open-universal relation's propositional translations.
The fact that the full disjunction has a provable
uniform generator does not prove the advice-prefix truth.

Assume P=NP in the standard universe. Choose an
actual standard FP SAT search algorithm g (finds a
valid satisfying assignment whenever one exists).
For X coding a formula A and Z coding an assignment
of appropriate polynomial length let

    Q(X,Z) := SAT(¬A,Z) → SAT(¬A,g(¬A)),

with the malformed encoding branch true. This is an open
LPV relation and is standard-true. The same two-round
guard above produces an allowed constant-advice EF
extension whose advice is the first prefix at every n.
The family can handle formula A of output length n
by building ¬A inside Q, avoiding a length-offset
issue in the advice index.

For any genuine tautology A, hardwire its n-bit code
in that first prefix. Since ¬A is unsatisfiable, the
ground expression SAT(¬A,g(¬A)) is false. Its
deterministic polynomial-time computation can be
evaluated with polynomial-size EF proofs, without any
proof of g's global correctness. The specialized
prefix therefore implies ¬SAT(¬A,Z), which implies A
with standard polynomial-size translation/syntax proofs.
Consequently B'_{n,1}→A has a polynomial-size EF proof.
The resulting allowed EF/1 system is polynomially
bounded. It is also an EF/O(log n) system, padding
the advice length and disjunction with constant-true
extra branches if required.

Thus

    P=NP ⇒ some CK Def. 6.7 EF/O(1) is polynomially bounded.

So the conjunction P=NP and H_const (or H_log)
from C1138 is impossible. This direct proof does not
use a PV1 proof of D or even a PV1 proof of the
chosen solver's correctness. The proposed assumption
must not be recycled as a nonvacuous condition.
The guard is analogous to the native implementation
reflection gate in C1136, but here it exploits the
actual definition of the advised proof system.

Another separate known fact ([Krajíček, On the
Computational Complexity of Finding Hard Tautologies]
(https://arxiv.org/abs/1212.1789)): a P-time printable
hard-tautology family exists iff the proof system is
not optimal (in the precise length-growing sense).
If P=NP and EF is not p-bounded, there exists a
p-bounded ordinary system so EF is not optimal.
Hence an alternative assumption “all P-printable
tautology families have short EF proofs” together
with P=NP and EF-not-p-bounded would also be
inconsistent. We reject that tempting repair.

## 2. Audit of the surviving nested bounding bridge

Let T be bare textbook PV1 or S^1_2 with the ordinary
polynomial-time definitional expansion. Such a theory
is axiomatizable by universal closures of bounded
formulas. All standard LPV functions have provable
fixed-polynomial bitlength majorants. The latter
means that for a tuple bounded by values of polynomial
bitlength in |a|, every fixed LPV operation lands at
another fixed polynomial bitlength scale. This is
sufficient for the cut argument, even when a function
is not monotone in its arguments.

We rechecked the nested Parikh lemma of C1138:

If T proves ∀a∃y∀x≤u(a,y)∃w R(a,y,x,w) with R bounded,
then for some standard k T proves

    ∀a ∃y≤B_k(a) ∀x≤u(a,y) ∃w≤B_k(a) R(a,y,x,w),

where B_k is a monotone cofinal family of fixed
polynomial bitlength value bounds such as
2^((|a|+2)^k). A tuple is feasibly packed.

Suppose no proof of a bounded version. Finite
monotonicity and compactness give a model with a
constant a failing every bounded version. Replace
it by a countably saturated elementary extension.
The downward union of the polynomial bounds on a
is closed under all T-functions and is a model of T,
because bounded formulas are absolute on an initial
substructure. The unbounded theorem holds in that
cut, choosing a common y, and every x below its
term u(a,y) has a witness in the cut. Fix that y.
For every sufficiently large k the ambient failure
of the bounded version supplies x within the *same*
term bound u(a,y) with no w≤B_k(a). The nested type
of failing all those witness bounds is finitely
satisfiable. Countable saturation with parameters
a,y produces x* within u(a,y), hence inside the cut,
with no represented witness. This contradicts the
theorem in the cut. The proof does not presume
collection in T or totality of variable exponentiation.

We found no mathematical defect in this argument
under the explicitly stated hypotheses. The countable
saturation invoked is an external metatheorem, not an
axiom of T. This lemma bounds both the common code
and all individual actual record lengths in a finite
input window. It is a **meta-provability implication**:
it does not claim that T plus D remains a bounded
axiomatization, or that T proves D→circuit upper
bounds as an implication with an additional unbounded
axiom D. Classical Parikh bounding and its
generalizations are not novel; the application to
the exact native existential sentence is the useful
project increment.

## 3. Native syntax and actual arbitrary-model resource audit

The pinned published revision
a43302e52ce6fe3a8eaac525bddbfa85df1fcf55 was consulted.
Relevant source files accompany this archive.
The binary source compiler encodes old number
variables by lengths and old strings by canonical
binary integers. This creates a syntactically
unbounded quantifier over representatives for a
bounded old number quantifier. We must not simply
say the compiled predicate is bounded by inspection.

In a textbook LPV model P take the old number sort
I={|x|:x∈P} and old string sort P. The number sort is
initial: for r≤|x|, feasible truncation/repetition of
the all-ones word provides a representation of
length r (including r=0). It is closed under + and *
by concatenation/smash followed by truncation.
The magnitude map is inclusion, canonical string
interpretation is the identity on binary codes, and
bits are the ordinary shift/remainder predicate.
These yield the fields of the project's
BinaryPVLiteralGrammar.Bridge, after interpreting
the intrinsic formed base operations by their usual
LPV operations. For an old bounded number term t on
represented lengths, there is a feasible word-bound
of bitlength t; every representative of length≤t
is numerically below it. Hence all quantified
representatives in compileBound may be explicitly
bounded by feasible LPV terms, equivalently quantified
directly over their length values r≤t with repeated
representation invariance. The operation bounds and
fixed old numeric formulas give polynomial-time
bit comprehension for this induced V0 interpretation.
These are standard textbook model/definitional
arguments; the project has the actual source
compile_exact theorem once a Bridge is supplied.
We do not claim this includes a kernel-checked
arbitrary-model interpretation of every intrinsic
PV code or the complete object-calculus replay.

### Exact SAT assignment bound

The actual [PaperIPrefixVerifier.lean]
(https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/research/atg/formalization/PaperIPrefixVerifier.lean)
lines 448–548 specifies:
- raw marked input length |F|=3N+1,
- cap≤N by explicit existsN N,
- assignment marked length |A|=cap+2,
- maxWitness, width, and every-clause-hit all have
  bounded old number quantifiers.
The ordinary empty branch has both lengths 1.
Therefore every accepted assignment satisfies
|A|≤|F|+1 (and ≤|F| in the nonempty N≥1 case).
The mathematical inequality is immediate from the
actual formulas, not an estimated bound from the
standard parser. By the preceding representative-
bound argument, both SAT and its negation are
ordinary bounded LPV predicates in every textbook
model under the intended interpretation.

### Exact first terminal resource bound

[PaperITerminalFormula.lean]
(https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/research/atg/formalization/PaperITerminalFormula.lean)
defines firstRecord as validNativeTraceFormula
and the positive chronology flag. In
[PaperIRankFormula.lean]
(https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/research/atg/formalization/PaperIRankFormula.lean)
dynamicBodyFormula explicitly enforces

    |Z|=1+rankSize+(τ+1) rowSize,

with rowSize≥1, terminal and every intermediate
transition rows. Consequently the elapsed numeric
τ≤|Z|. The separate capped-clock record has length
(d+1)(τ+1)+1. No assumption about existence of
unbounded (n+2)^d is required. Once nested bounding
gives a uniform polynomial bitlength bound on both
records, all elapsed numerical τ and code length
are bounded by polynomial in input length.

### Deterministic simulation across different horizons

The native record width depends on elapsed τ. A
simulation out to fixed polynomial H(n) generally
uses a larger rectangle. To compare, view both
rows as having the same state and input head,
five work heads and work tape contents on positions
≤τ. Every head starts at zero and moves at most
one per step. By induction a head after i steps
is ≤i. For i≤τ, all reads/writes are in the
common tape prefix. The scan table is determined
by the same code, input, state and scanned symbols.
Thus the next-state, head movements and changed
cells agree, preserving equality of the common
row. Beyond τ the larger simulation has never
visited any cell by time τ, so those cells are
blank. Both agree on the actual first terminal
flag and the larger simulation thereafter holds
terminal state fixed.

In PV1 package each normalized row as a polynomial
bitlength word produced by safe fixed-bound bit
comprehension: append zero head indicators and
blank tape cells to the represented prefix.
Use equality of packed rows as an open formula;
comparison of the bounded fields is justified by
bit extensionality and the one-hot checks.
The fixed H(n) is represented by a polynomial-
length clock marker, so all indexing/row
operations and the unrolled circuit are LPV
functions. Open ordinary induction on the time
row (obtainable by feasible bisection from PIND)
proves the invariant. This is the mathematical
internal simulation argument with bounded steps,
rather than treating standard Python results as
arbitrary-model correctness. C1128–1130 already
constructed literal fixed-clock row recursions,
and C1138's finite circuit implementation realizes
the identical deterministic updates.
This cycle's Lean proves prefix agreement and
terminal verdict equality for general deterministic
scan tables; the full literal bounded-arithmetic
proof object is still not kernel-formalized in
Lean.

Result: the C1138 stand-alone metatheorem remains:

    T ⊢ D  ⇒  T ⊢ SAT ∈ SIZE(poly)

for the actual existential code/variable-degree
terminal computation sentence in the ordinary
textbook interpretation, under the outlined
mathematical native compiler interfaces. This is
the substantive bridge, **not** its withdrawn broad
advice corollary. For each input-length parameter,
first bound all complete actual records at once,
then construct one circuit using the common
code and fixed polynomial horizon, then use
the PV-provable witness-preserving SAT
self-reduction (Cook–Krajíček §2) for search.
No named standard solver proof is alleged.

The cut argument would also apply to the actual
unclocked total-terminal-decision sentence UDec:
polynomially bounded records suffice, even without
a clock witness. Thus under the separate
nonuniform-consistency condition below even
provability of global total SAT decidability by
one actual machine is obstructed; this is a side
observation, not a replacement for conventional D.

## 4. Corrected nonvacuous conditional routes

**Condition C_T (standard distinct open problem).** For each
fixed k, textbook T does not prove the assertion that
SAT has circuits of size n^k (allow the conventional constants
and sufficiently-large-n convention). Equivalently the
scheme of corresponding fixed-polynomial SAT circuit lower
bounds is consistent with T: any finite conjunction of
the negated upper bounds follows from the strongest exponent,
so compactness applies. This is the ordinary nonuniform
circuit-upper-bound consistency problem in bounded arithmetic,
not the lower-bound statement about a particular named
polynomial-time solver and not conventional D itself.

**Corrected conditional theorem.** Assuming P=NP and C_T,
the actual conventional D is independent of T
(PV1 or S^1_2).

If T proved D, the bridge would supply a proof of a fixed
polynomial upper bound, contrary to C_T. If T proved ¬D,
standard model soundness and P=NP would be contradicted.
This is a meaningful logical reduction from a separate
longstanding open proof-theory problem. There is no assertion
that P=NP+C_T has been proved consistent; importantly it
does NOT entail the broad CK advice condition that we just
showed impossible.

Reference: [Bydžovský–Krajíček–Oliveira, Consistency of
Circuit Lower Bounds with Bounded Theories]
(https://arxiv.org/abs/1905.12935), Theorem 1.1.
Their unconditional fixed-degree nonproof results
allow the language to depend on the exponent; they
do not by themselves give C_T for the one SAT
language. Do not substitute “there exists an NP
language hard at n^k” for the necessary single SAT
bound statement.

There is also a canonical proof complexity version:
For each fixed polynomial p, write the quantified
Boolean upper-bound formula with free size marker
implicit as

    U_{p,n} := ∃ circuit C of size≤p(n)
               ∀ formulas F, assignments a of the
                 encoded bounded input length
               [Verify(F,a) → Verify(F,C(F))].

Use ordinary Tseitin/quantified gate consistency
and length guards. This canonical formula is
existential-universal with bounded circuit descriptor
and universal inputs. Under P=NP the standard
formulas U_{p,n} are valid for a sufficiently large
fixed p; validity alone need not imply efficient
proofs in a concrete system. A proof in PV1 or
S^1_2 of the fixed upper-bound sentence yields
polynomial-size quantified propositional G2*
proofs of this family by the standard translation
into the system for S^2_2 (or equivalently the
appropriate bounded-existential-universal proof
translation; no size lower bound is asserted).
Thus a sufficient purely proof-size hypothesis
for C_T is that **every** fixed p either has
invalid instances or the family U_{p,n} is not
polynomial-size G2*-provable. This is a canonical
upper-bound proof complexity problem independent
of an arbitrary refuter/guard implementation,
not a solution to it.

### Restricted advised-EF alternative, not the broad class

Restrict the CK disjunctions to the actual, fixed
SAT-search correctness matrix of their equation (4),
with polynomial circuit generators C_i and their
actual shared input/previous counterexample layout,
rather than any open predicate ϕ. The hypothetical
PV1 proof of D would give the CK proof and a
polynomially bounded EF/O(1) system in this restricted
class. Therefore P=NP plus non-p-boundedness of all
such **SAT-specific** extensions also suffices.
The trivial guard above does not establish p-boundedness
in this restricted class, because it changes ϕ.
We have NOT established that this restricted extra
hypothesis follows from plain EF lower bounds.

Equivalently, if D is provable while plain EF is
not p-bounded, some SAT-specific CK uniformly
EF-provable KPT disjunction must have superpolynomially
hard *minimal tautological prefixes*: otherwise a
short EF proof of the prefix plus any short advised
conditional proof B'→A (simple substitution and
modus ponens) gives short EF proofs of A,
contradicting EF non-p-boundedness. Under P=NP
the minimal prefix index can be determined
externally by a polynomial-time tautology test
over the constantly many prefixes. This yields
a P-constructible, highly structured candidate
hard family, but its EF lower bounds are not
proved. Thus a SAT-specific prefix-elimination
property together with EF not p-bounded would
also imply D nonproof. Unrestricted prefix
elimination is impossible as a repair: the guard
construction can install arbitrary true open
predicates as prefixes, and under P=NP+EF
not p-bounded there are uniformly printable
hard tautologies.

## 5. Prior-art caution and a precise next research target

Pich–Santhanam's introduction to [Towards P≠NP from
Extended Frege Lower Bounds](https://arxiv.org/abs/2312.08163)
mentions consistency of SAT∉P/poly from proof
system non-p-boundedness, citing Krajíček's
2019 book. This particular broader phrasing
needs source-level adjudication against the
more precise CK07 Theorem 6.8 and BKO20
results. We did not verify a theorem in the
cited book establishing C_T for textbook PV1
from ordinary EF lower bounds. A reliable
standard result is consistency of NP≠coNP /
no named PV-provably correct solver under EF
non-p-boundedness (Oliveira Thm. 5.4; CK07
§6). We will not promote the ambiguous
introductory wording into a stronger result.
If the book's exact theorem really establishes
C_T with the required syntax and theory, it
would combine with the verified bridge to
replace the withdrawn assumption by plain EF
lower bounds; locate and check that theorem.

For the main program the high-value work is to
resolve C_T or its SAT-specific proof-complexity
consequence under a natural truth assumption,
not to generate more syntactically guarded proof
systems. The literal source-model interpretation
has been audited mathematically; further complete
object-calculus formalization is also useful.
No extension of the negative random-oracle/SIS
refuter route is appropriate here.

## 6. Verification and explicit status

Lean 4.26.0: 17 audited results, no sorryAx.
These include actual arithmetic assignment/trace
bounds, the two-round CK guard and sound
specialization, deterministic scan agreement,
head displacement, row-update agreement and prefix
induction with terminal verdict equality.
Python: 257,629 controls including native five-tape
prefix comparisons with different unreachable cell
values, actual raw verifier lengths, trivial KPT
two-round guard, and literal size checks.
We do not formalize full countable saturation,
proof translation or CK systems in Lean here.
The previous report's broad advised-EF condition
is withdrawn; the classical model reasoning and
conventional D circuit bridge are retained at the
mathematical textbook level. No conventional
independence from P=NP alone or P≠NP alone is
established. No public repository changes.
