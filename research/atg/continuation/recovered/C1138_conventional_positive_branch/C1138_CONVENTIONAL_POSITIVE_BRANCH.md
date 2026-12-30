# Cycle 1138 — conditional independence of the conventional P=NP sentence via bounded records

27 December 2026. **Positive theorem for the main target**, not a
surrogate fixed-degree lower bound. We find a proof-strength bridge
from a hypothetical PV1 or S^1_2 proof of the project's *actual*
existential, variable-degree, terminal-computation statement D to
a provable polynomial-size SAT circuit upper bound. With
Cook–Krajíček's proof systems with advice, this gives conditional
independence of D under P=NP and a specific proof-complexity
lower-bound assumption. In particular, it covers the existential
machine code and degree that may be nonstandard in a model;
it does not conflate D with the correctness of one named standard
SAT solver. The new project-specific bridge is a mathematical
model-theory/encoding argument, not a complete object-calculus Lean
derivation. The general boundedness and proof-complexity techniques
are classical; no literature-priority claim is made.

## 1. Exact statement and why the named-algorithm argument is insufficient

At pinned reproducibility revision a43302e52ce6fe3a8eaac525bddbfa85df1fcf55,
[PaperIOrdinaryVerifier.lean](https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/research/atg/formalization/PaperIOrdinaryVerifier.lean),
lines 109–123, defines OrdinaryTDecFormula:

    D := ∃E ∃d≥1 (ValidDecCode(E) ∧
          ∀F [Marked(F) →
             ((ClockedTerminal(YES,E,F,d) ∧ OrdinarySAT(F)) ∨
              (ClockedTerminal(NO,E,F,d) ∧ ¬OrdinarySAT(F)))]).

[PaperIActualDecisionSyntax.lean](https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/research/atg/formalization/PaperIActualDecisionSyntax.lean),
lines 186–203, supplies literal positive-existence of elapsed time,
size/rank parameters and two marked records: an actual first
terminal trace and a capped polynomial-clock word. The degree is
an ordinary model number, not an externally fixed numeral.
[PaperIIBinarySharpSAT1071.lean](https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/research/atg/formalization/PaperIIBinarySharpSAT1071.lean)
gives binary_standard_iff: D is true in standard N iff P=NP.
Its particular source calculus's axiom interpretation is a separate
issue; we work with the corresponding ordinary textbook L_PV
formulation, using the checked native syntax and the mathematical
internal simulation interfaces of C1128–1130. All three pinned
source snapshots are included for audit.

The well-known theorem that superpolynomial EF proof-size lower
bounds rule out *any designated PV-function symbol* g having a
PV1 proof of its SAT-search correctness does not automatically
rule out a PV1 proof of D. Classical existential-universal
witnessing can depend on counterexamples.

A concrete logical counterexample to that inference: fix a true
but T-unprovable universal Q, ∀x Q(x), with Q open. Let candidates
be either an ordinary code or an exception code carrying x.
The ordinary candidate is correct on y iff Q(y); an exception
candidate carrying x is correct on every y iff ¬Q(x).
Classical T proves existence of a universally correct candidate
by excluded middle. In standard N all standard exceptions are
incorrect, the ordinary candidate is correct, but its correctness
is unprovable. In a model with ¬∀x Q(x) a nonstandard exception
candidate can witness the existential assertion. Even a
finite-join variant of this toy family does not turn an
arbitrary existential proof into a finite standard witness.
This does not describe SAT itself; it shows precisely why
Herbrand/KPT alone cannot justify that proposed inference.

We sidestep the named-witness inference by bounding **finite
windows of all inputs simultaneously**, with a different
possibly nonstandard code per window.

## 2. Nested Parikh bounding lemma

We use a simple cut/saturation version of generalized Parikh
bounding, stating all assumptions. Let T be a theory
axiomatizable by universal closures of bounded formulas in the
ordinary binary bounded-arithmetic language with FP function
symbols (PV1, S^1_2 in its conservative L_PV expansion, and
other usual bounded theories have this property).
Each FP function has a T-provable fixed-polynomial bitlength
majorant. Let B_k(a) be a standard increasing cofinal family
of value bounds with polynomial bitlength in |a|, e.g. FP
terms of size 2^((|a|+2)^k) for each fixed k≥1.
They are increasing in every model, and their downward
union is a term-closed initial cut containing a.

**Lemma (nested existential bound).** Suppose T proves

    ∀a ∃y ∀x≤U(a,y) ∃w R(a,y,x,w),                    (1)

where U is a term and R is a bounded formula. Then for some
fixed external k, T proves

    ∀a ∃y≤B_k(a) ∀x≤U(a,y) ∃w≤B_k(a) R(a,y,x,w).      (2)

The same applies to fixed finite tuples y,w using feasible
pairing. The theorem is not a general boundedness claim for
formulas with unbounded universal quantifiers.

Proof: suppose no k gives the provability of (2).
For every k, T together with a new constant a and the
negation of the bounded instance at a is consistent; any
finite set of these negations is consistent by choosing
the maximum k, since the bounded assertions are monotone
in k. By compactness choose M satisfying all those
negations, and pass to a countably saturated elementary
extension, retaining the same constant a. Set

    I = { b∈M : b≤B_j(a) for some standard j }.

This is an initial substructure containing a and closed
under all LPV functions. Every bounded formula with
parameters in I is absolute between I and M. In particular
I satisfies T because its axioms are universal closures
of bounded formulas. By (1), choose y∈I such that every
x≤U(a,y) has an R-witness in I. Let j0 bound y.

For every j≥j0, the chosen model's failure of (2) at j
supplies x_j≤U(a,y) for which there is no w≤B_j(a)
satisfying R. With y and a now fixed, the type

    x≤U(a,y),
    ∀w≤B_j(a) ¬R(a,y,x,w)    for every standard j

is finitely satisfiable (use a largest j≥j0).
Countable saturation gives one x* realizing it.
As U(a,y)∈I and I is initial, x* belongs to I.
Equation (1) in I supplies w*∈I satisfying R.
Some j bounds w*, contradicting the type by absoluteness.
Thus a fixed k and the actual T-proof of (2) exist.

This proof does NOT assume a collection axiom in T.
In particular it does not move ∃w before a bounded
universal quantifier as a logical equivalence. Instead
it uses the hypothetical *proof of the global statement*
and the fact all polynomial length initial cuts satisfy T.
This distinction is why the conclusion follows despite
the variable clock and separate unbounded witness objects.

The proof is a classical metatheorem. Standard Parikh
bounding and generalizations are discussed, for example,
in [Buss, Bounded Arithmetic thesis](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/Buss_Thesis.pdf)
and [A Conservation Result Concerning Bounded Theories]
(https://mathweb.ucsd.edu/~sbuss/ResearchWeb/collectionBA/collectionBA_OCR.pdf).
We give the above direct proof to audit precisely the
nested bounded-universal case used here, without requiring
a stronger collection theorem or claiming a new general
Parikh theorem.

## 3. Apply the lemma to the *actual* decision sentence

Assume T proves D, where T is textbook PV1 or S^1_2 with
the intended mathematical literal encoding.

For any binary size marker a, put n=|a|, and choose a
fixed FP term U(a) whose represented numerical bound
contains every marked raw input of length≤n (e.g. value
2^{n+1}, using the marker representation). From D derive

    ∀a ∃y ∀F≤U(a) ∃w R(a,y,F,w),                     (3)

where y packs the one common legal code E and degree d,
and w packages the displayed first-terminal trace,
timing/rank numbers, capped-clock record, decoded verdict,
and when needed positive SAT assignment. On unmarked F
the condition is vacuous (with a fixed dummy w).
The legal-code and d≥1 conditions are included in R.

**Why R is bounded.** OrdinarySAT(F) asserts existence of
an assignment accepted by the literal raw verifier. For
a valid marked formula the maximum variable name is
written in unary, and the verifier requires exact
assignment size tied to that maximum. Thus every
accepted assignment word has length bounded by a fixed
polynomial in |F| (in fact linear suffices up to markers).
The empty case is explicitly covered in the source.
Malformed marked words have no accepted assignment.
Consequently both OrdinarySAT and its negation have
a bounded formula presentation using an FP term of F
as the value bound. A correct positive terminal has
the bounded positive assignment condition, a correct
negative terminal its bounded universal negation.
The terminal and clock check predicates are bounded
bit scans over their supplied literal record objects.
No unbounded exponentiation function need be present
and no unbounded quantifier remains in R once y,w
are supplied. These native facts were analyzed in
C1128–1130 and previously in C1133. We invoke them
as mathematical textbook interpretation facts, not as
a completed object-calculus Lean proof.

Apply the lemma to (3). There is a standard fixed k
such that T proves existence for every n of one y
of bounded bitlength, and for **all** F of length≤n
there is a complete correct terminal record w with
bitlength≤a fixed polynomial P(n).

This is the new crucial resource bound. It bounds the
**actual time**, not merely d's binary length. The
first-terminal rectangle contains τ+1 rows with positive
width, and the literal capped-clock word has length

    (d+1)(τ+1)+1.

Therefore the numeric elapsed τ, degree d, code length,
and all represented trace lengths are bounded by fixed
polynomials of n (up to feasible tuple decoding). The
potentially nonstandard variable degree cannot evade
this bound once all literal records are polynomially
bounded across the window. We do not need to compute
the potentially enormous power (n+2)^d.

Now unroll the deterministic native machine E into one
ordinary finite Boolean circuit over the input bits
with a fixed common horizon H(n)≥P(n) (a larger
polynomial if necessary). This circuit ignores d.
It checks the raw grammar and implements the actual
native row transitions up to H(n), holding terminal
configurations fixed. The code is hardwired into the
circuit; its length is polynomial in n. Its size is
at most a fixed polynomial of n, |E| and H(n).
By the literal deterministic simulation invariant,
any correct first-terminal trace within horizon H
agrees with this simulation; hence each output bit
is the actual correct SAT decision for that F.

The standard textbook PV1 internalization uses
fixed-polynomial, safe bit recursion and the
first-terminal uniqueness of the native transition
relation (the same fixed-horizon construction that
C1128–1130 used). In particular, with a free bitstring
code of polynomial length, it forms the circuit by
direct bounded comprehension of state/input-head/
work-head/tape-symbol updates. Correctness follows by
bounded induction on the H time positions, all
represented. No uniformity in the original variable
d is assumed. The included Python actual native circuit
compiler gives an independent concrete realization of
these updates, including nonconstant input-dependent
examples. The full arbitrary-model proof in the
original Lean source calculus remains an audit task.

The resulting T-provable circuit sentence is precisely
a standard NP⊆P/poly assertion. To use Cook–Krajíček's
formulation, first transport the raw marked CNF decision
to ordinary SAT by the polynomial, witness-preserving
CNF encoding; this is the same feasible Cook–Levin/
literal grammar interface as C1129. Use SAT
self-reduction on input formulas and all their
polynomial-length partially assigned subformulas
within a common enlarged input window. With the
decision circuit fixing those query lengths, the
search circuit has polynomial size and provably outputs
a satisfying assignment whenever one exists. In
[Cook–Krajíček, §2, equations (2)–(4)]
(https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf),
this self-reduction is explicitly provable in VPV.
We obtain a fixed polynomial size exponent and one
circuit per n; no standard uniform solver
correctness proof is claimed.

**Bridge theorem (textbook level):**

    If T ⊢ D, then T ⊢ SAT ∈ SIZE(poly),
    in the ordinary bounded-size circuit formulation
    (thus T ⊢ NP ⊆ P/poly).

This bridge applies also to fixed-clock D_s,
but unlike the trivial fixed-clock argument it handles
the actual variable-degree code and unbounded terminal
record quantifiers. The general boundedness and circuit
simulation methods are classical; the scope-specific
consequence is the new project result.

## 4. Conditional independence of the conventional sentence

Cook–Krajíček [Consequences of the Provability of
NP ⊆ P/poly](https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf)
(2007) study the standard two-sorted presentations VPV
and V^1 corresponding to the familiar first-order PV1
and S^1_2 polynomial-time theories. Theorem 3.4 says
VPV-provable NP⊆P/poly is equivalent to provable
coNP⊆NP/O(1). Theorem 6.8 says this latter provability
implies that **some of their EF/O(1) proof systems**
is polynomially bounded. They give the analogous
V^1 / O(log n) variant after Theorem 6.7 and in
Theorem 5.1 for the circuit/advice assertion.
Definition 6.7 is essential: these are EF augmented
by a true finite/logarithmic advice prefix of a
polynomially generated EF-provable KPT disjunction,
not arbitrary proof systems with advice.

Define **H_const**: no CK-Definition-6.7 EF/O(1)
proof system is polynomially bounded.
Equivalently every such fixed system has a sequence
of tautologies requiring superpolynomial proofs.
Define **H_log** analogously for their EF/O(log n)
extensions. H_log implies H_const, since constant
advice is included (padding extra advice bits if
necessary). Both are stronger, open proof-complexity
assumptions than merely ordinary EF not being
polynomially bounded. We do not assert either from
P=NP, nor that their conjunction with P=NP is known
consistent. The implications below are conditional
mathematical statements.

**Main theorem (conditional positive-truth branch).**

    P=NP and H_const
        ⇒ the conventional D is independent of PV1.

    P=NP and H_log
        ⇒ the conventional D is independent of S^1_2
           (and hence of PV1).

Proof: If PV1 proved D, §3 would give provable
NP⊆P/poly. Cook–Krajíček's Theorems 3.4 and 6.8
then give a p-bounded CK EF/O(1) proof system,
contrary to H_const. Their corresponding
S^1_2/O(log n) result gives the second implication.
Under P=NP, D is true in the standard model by
binary_standard_iff, so soundness rules out a proof
of ¬D in either theory. Both sides are therefore
unprovable under the indicated assumptions.

A proof of H_const, with P=NP as hypothesis, or an
independently accepted H_const condition, gives a
conditional result for the full conventional D,
not merely the fixed named-function scheme of
Oliveira's OP 5.3. This is stronger in scope than
the previously known inference from plain EF lower
bounds to nonproof of each designated solver. It
also needs the correspondingly stronger assumption
on the CK advice-proof systems.

**Important caution:** plain EF not polynomially
bounded does NOT without further work imply
H_const. Nor is any arbitrary proof system with one
advice bit the CK Definition-6.7 extension.
Cook–Krajíček distinguish these concepts: they also
describe a functional one-bit system simulating all
ordinary proof systems, a different advice model.
The result is not "if P=NP and every Cook–Reckhow
system has hard tautologies," which would be
inconsistent with P=NP.

If one additionally proved every such CK constant-
advice EF extension polynomially size-simulated
by ordinary EF, then plain EF non-polynomial-
boundedness would imply H_const and recover the
desired simpler hypothesis. The size-simulation/
prefix-extraction question remains open. It is
a concrete next high-value objective. No assumption
is made here that a true nonuniform SAT circuit
family or existence of standard EF proofs supplies
a PV1 proof.

## 5. Verification and limitations

Lean 4.26.0: 12 audited declarations, no sorryAx.
They formalize the logical saturation-to-common-
bound implication with abstract saturation,
monotonicity, numeric elapsed/degree domination by
actual record lengths, circuit scaling, and the
logical named-witness/finite-merge counterexample.
The actual countably saturated model construction,
bounded-theory absoluteness, complete source
syntax interpretation, and Cook–Krajíček results
are external mathematical metatheorems, not
fully formalized here.

Python: 242,963 finite checks. Includes exact native
five-work-tape Boolean gate compilation from a
hardwired physical transition table with any
numerical horizon (no degree computation);
compares actual native machine executions to
circuit state/input-head/work-head/tape outputs
on random legal tables and on nonconstant direct
and work-tape parity machines. The code verifies
finite simulation controls and scale inequalities,
not the semantic proof of nested Parikh bounding.
The native simulator/serializer dependency is
copied unchanged from C1130. Pinned published
source snapshots are included for quantifier audit.
No public repository changes.

This cycle advances the main goal by a concrete
conditional conventional-independence theorem.
The P≠NP-alone route remains open. The next
step should be a critical independent mathematical
audit of the nested bound and actual PV1 circuit
translation, followed by an attempt to weaken
H_const/H_log to ordinary EF lower bounds or
another natural comparable assumption. Do not
equate the known named-solver theorem with this
stronger existential statement.
