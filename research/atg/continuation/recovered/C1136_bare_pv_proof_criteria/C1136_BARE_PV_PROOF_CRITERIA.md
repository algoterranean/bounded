# Cycle 1136 — canonical proof-complexity criterion and a native reflection gate

27 December 2026. The objective is conditional independence of
conventional P vs NP, preferably under P≠NP alone, in PV1 or stronger.
Cycle 1135 characterized nonproof of fixed-clock witnessed SAT search
lower bounds over the true universal theory U. This cycle addresses
the strictly different problem of **bare** PV1. We obtain an
implementation-independent quantified proof family that is the correct
target for a proof-size attack, an exact uniform proof-generator
criterion, and a physical native-code construction showing why making
one chosen refuter's correctness hard is insufficient. No new
independence theorem under P≠NP alone is established.

## 1. Exact bare-theory criterion

Retain the fixed standard degree s≥2, actual native search machine
code e, and positive witnessed failure relation R_s(e,z) from C1135.
The certificate z includes a satisfiable raw formula with a genuine
assignment and a clocked search failure (or an illegal code case).
For fixed s, all native simulation, certificate construction and
checking are polynomial time. Use the LPV characteristic-function
presentation of R_s. Let

    L_s = ∀e ∃z R_s(e,z),
    Correct_s(f) = ∀e R_s(e,f(e)),

where f is a designated polynomial-time implementation represented
by a function symbol. As in C1130/C1135, relating the QF presentation
to every literal source predicate still uses the mathematical
fixed-clock object-language bridge, not a completed Lean derivation.

**Theorem A (bare PV1).**

    PV1 ⊢ L_s
       iff some FP implementation f has PV1 ⊢ Correct_s(f).

The nontrivial direction uses the universal presentation of PV1
and Herbrand's theorem: from a proof of the universal-existential
sentence obtain a provable disjunction of finitely many polynomial-time
term witnesses. Define f by checking them in order using R_s and
returning the first valid one, with any default if none. The proof of
the disjunction and the fixed finite case distinction prove
Correct_s(f) in PV1. The other direction is introduction of ∃.
This is more demanding than the true-universal characterization:
standard existence of an FP refuter alone does NOT yield a PV1
proof of its correctness. Herbrand alone gives that correctness
proof only when the starting statement actually has a PV1 proof.

Under P≠NP, standard L_s is true for every s but its provability
can differ. Under the mathematical C1130 record/decision bridge,
nonprovability of L_s in the ordinary PV1 presentation for one
fixed s would yield a model of T2 with the conventional two-sided
decision sentence D. Standard N satisfies ¬D under P≠NP. Thus
this fixed-clock refuter problem is a sufficient attack on
conventional independence. Neither its nonproof nor a bridge
for an arbitrary syntactic reformulation has been inferred
merely from standard truth.

Classic source: [Oliveira, Meta-Mathematics of Computational
Complexity Theory, Thm. 3.1](https://arxiv.org/pdf/2504.04416),
the universal presentation and Herbrand theorem for PV1.

## 2. A canonical proof-size target independent of refuter implementation

For any fixed polynomial p, define, for each input-code bound n,
a quantified Boolean formula with free input bits e and existential
output bits z and gate bits w:

    Q_{s,p,n}(e) := ∃z,w Check_{s,p,n}(e,z,w).

Use explicit length markers/padding so the e bits encode every
code of length at most n, z encodes every candidate certificate
of size at most p(n), and invalid candidate codes follow the old
fixed certificate branch. Check is the Tseitin graph of the
fixed polynomial-time R_s checker and its acceptance bit,
including well-formedness and exact length bounds. The universal
closure over e is understood, not added as a second block when
asking the Sigma1 quantified-propositional proof question. All
formula sizes and translations are polynomial in n for fixed s,p.
Thus correctness of this family means bounded totality, not
merely that one machine fails at some length. The construction
is independent of the choice of any refuter f.

**Theorem B.** If PV1 proves L_s, then for some fixed p the family
Q_{s,p,n} has uniform polynomial-size tree-like G1* proofs.
(In fact the proof generation can be feasibly formalized in
the corresponding bounded-arithmetic presentation.)

Proof: Theorem A supplies a PV-provably correct FP selector.
Its output length has a fixed PV-provable polynomial bound p.
Hence PV1 proves the corresponding universally closed bounded
Sigma^b_1 sentence. Via S^1_2's standard translation into G1*,
the claimed proof family follows. Alternatively translate
the refuter's correctness to Extended Frege, introduce the
selector and checker gate definitions and the bounded output
witnesses, then existentially quantify these gates. This is
the familiar equivalence of extended propositional proofs
of existential statements with G1*.

**Corollary.** For any one s, if for *every* fixed polynomial
p the family Q_{s,p,n} either fails bounded totality at some
lengths or lacks polynomial-size G1* proofs, then PV1 ⊬ L_s.
In particular if the R_s relations are known total with an
explicit polynomial horizon (Cycle 1135, e.g. under absence
of robust circuit easiness), the actual proof-complexity
target consists of a sequence of explicit valid quantified
formulas. Proving a lower bound on a single arbitrarily chosen
horizon is insufficient: a provable refuter could use a larger
polynomial length bound. We do not have such lower bounds.

### The exact connection to nonuniform refuters

A classical result gives a polynomial-time witness extractor
for a G1* proof of a formula ∃z,w A(z,w,e) with arbitrary
assignment to the free input bits e. In fact on Sigma1
formulas G1* is p-equivalent to ePK: from its proof one can
extract an extension cedent and a propositional proof of
the matrix with those extension variables. See Cook–Nguyen,
[Logical Foundations of Proof Complexity, Thms. 7.45 and 7.48]
(https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf),
chapter 7.4.1 (the draft numbering therein).

Apply this directly to the canonical Q family.

* If there are polynomial-size (even nonuniform) G1* proofs
  of Q_{s,p,n}, there are polynomial-size nonuniform Boolean
  circuits producing R_s witnesses for all e of length≤n:
  hardwire the proof for that n in the extractor, unroll it,
  and discard the checker gate values.
* More precisely, G1* short proofs are equivalent, with
  polynomial overhead, to the existence of polynomial-size
  selector circuits C_n **together with** polynomial-size EF
  proofs of their universal correctness (with the standard
  extension-cedent/checker circuit encoding). One direction
  is the preceding ePK transformation; the other introduces
  extension-gate definitions and existentially quantifies
  the output and checker wires. Merely having true selector
  circuits C_n does not imply such correctness proofs in EF.

Thus a circuit lower bound against all bounded refuter selectors
also suffices for PV1 nonproof, independently of any particular
implementation. Less demanding lower bounds on the EF correctness
proofs could suffice even when nonuniform selectors exist; the
short-proof equivalence is the right precise target for that.
The basic QBF/extraction correspondence is classical; its
specialization to the literal fixed-clock failure relation
is this project's concrete calibration, not a claim of novelty
for quantified propositional proof theory.

If EF is itself polynomially bounded on ordinary propositional
tautologies, then the true correctness translations of any
polynomial-size selector circuits have short EF proofs. Under
that additional assumption the nonuniform G1* proof criterion
reduces exactly to the existence of polynomial-size selector
circuits. No claim that EF is polynomially bounded follows
from P=NP alone (only existence of some polynomially bounded
Cook–Reckhow system does). Furthermore, nonuniform short
proofs are not themselves a bare-PV1 correctness proof.

### Uniform provably verified proof generators: exact equivalence

For completeness the uniform formulation now gives a genuine
equivalence. In textbook PV1 the following are equivalent
(up to the usual fixed translation conventions):

1. PV1 ⊢ L_s.
2. There exist a fixed polynomial p and FP proof generator g
   for the Q_{s,p,n} family such that S^1_2 (or its
   corresponding polynomial-time definitional presentation)
   proves that for every unary size marker g outputs a
   correct G1* proof of the canonical formula.
3. There exist f and an FP generator of EF proofs of the
   propositional translations of Correct_s(f), with
   correctness of this proof generator provable in PV1
   (equivalently S^1_2 for the relevant universal assertions).

1⇒2/3 is the uniform feasible translation theorem and
Theorem A. 2⇒1: S^1_2 proves the relevant reflection/witness
soundness principle for G1* on Sigma1 quantified formulas.
From the proved generator correctness, choose n=|e| and
apply reflection/extraction to get an actual R_s witness
within p(|e|). The result is a universally closed bounded
Sigma^b_1 theorem of S^1_2, hence conservatively provable in
PV1, and implies L_s. 3⇒1: EF soundness and correctness of
the formula translation are provable in the corresponding
PV1 presentation. Reflecting the verified proof, then
substituting any input e of length n, yields Correct_s(f).

Sources: Cook–Nguyen, above; [Krajíček–Pudlák, quantified
propositional calculi and bounded arithmetic]
(https://users.math.cas.cz/~pudlak/quantified.pdf);
[Cook, Feasibly Constructive Proofs]
(https://www.karlin.mff.cuni.cz/~krajicek/cookpv.pdf);
[Oliveira, Thm. 3.1 and §3.2](https://arxiv.org/pdf/2504.04416).
These are classical formalizable translation, reflection and
conservation results. The detailed implementation of those
metatheorems in the original project's Lean object calculus
is not claimed here.

**Nonuniform vs uniform warning.** Even polynomial-size
proofs for every standard n, or a genuinely FP proof generator
whose correctness PV1 cannot prove, do not justify invoking
reflection within PV1. That is precisely the distinction
between standard truth, true universal theory, and bare
PV1 that C1135 exposed.

## 3. A physical native tag compiler

We now demonstrate why proving that the correctness translations
of one chosen refuter are hard cannot settle the *existence*
of a provably correct refuter.

For any binary payload x of length n, define a legal native
search code tag(x) with q=n+1 live states. In all 36 scan
rows of state 0, the destination is q+1 (reject), the
two tape writes are zero, all three head moves stay, and
the output action is zero. Each remaining state i+1
is unreachable; all its rows also target q+1, but its
output action is 1 or 2 according to payload bit x_i.
The raw code uses the original serializer:

    q unary header ones, zero separator;
    36q rows of width bitlength(q+1)+12;
    final marker 1.

All destinations and actions are legal. Every input is
rejected after exactly one native step, irrespective of x.
There is an FP decoder that accepts exactly this tag
shape and reads the output action of each unreachable
state. It obeys decode(tag(x))=x. The code length

    m(n) = n+3 + 36(n+1)(bitlength(n+2)+12)

is O(n log(n+2)). For fixed n every bit of tag(x) is
a constant, x_i, or ¬x_i: only the two action bits in
those unreachable rows vary. Thus substituting tag(x)
into a propositional correctness translation is a direct
literal substitution of polynomial size, not a costly
uniform program simulation or an unproved compiler
equivalence.

Let z_bad be the deliberately invalid positive failure
certificate consisting of a raw formula with an empty
clause, an empty assignment, and any fixed dummy record
if using explicit record variables. By legal tag code
and the literal SAT verifier, for every x

    ¬R_s(tag(x), z_bad).

By contrast z_good based on the empty conjunction, empty
assignment and the rejecting one-step certificate is a
genuine failure of every tag. Both are constant-size
test cases except for a literal certificate's code metadata,
which the fixed-degree characteristic function handles.
The fixed unsatisfiable formula in z_bad suffices to
invalidate it regardless of record fields. The requisite
local identities are provable in textbook PV1 with
literal bit comprehension and bounded record checks;
we check the finite-state rows and arithmetic separately
in Lean/Python rather than claiming a complete object proof.

## 4. Arbitrary true universal assertions as correctness gates

Let Q(x) be any PV characteristic predicate (Boolean-valued),
f any FP refuter implementation, and define

    safe_Q(e) = true if decode(e) is absent,
                Q(x) if decode(e)=x;

    f_Q(e) = f(e)     if safe_Q(e),
             z_bad    otherwise.

The function is FP. If Q is true in the standard model for
every x, then f_Q=f **pointwise as standard functions**.
It changes no actual output whatsoever.

**Theorem C (exact guard equivalence).** In the mathematical
PV1 characteristic-function presentation with the simple tag
identities above,

    Correct_s(f_Q)
       ↔ Correct_s(f) AND ∀x Q(x).

For the forward direction, instantiate correctness at
tag(x). If Q(x) is false, the returned certificate is z_bad
which cannot be valid, contradiction. Thus Q holds universally
and the guarded algorithm equals f everywhere; its correctness
implies correctness of f. Conversely if both f's correctness
and universal Q hold, the guard always passes. The proof is
a finite case distinction with LPV functions; no complexity
assumptions are used in the equivalence itself. In particular,
if a provably correct f exists but Q is true and unprovable,
there is an **extensionally identical** actual refuter f_Q
whose correctness is unprovable. The existence of the other,
provably correct refuter is unaffected.

The strength of the actual output relation is therefore not
measured by proof difficulty of an arbitrary implementation.
Provably equivalent programs preserve correctness proofs;
mere equality of their standard input/output graphs does not.

**Corollary C1 (propositional transfer).** Substitute the
native tag projection x↦tag(x) into the correctness
translation of f_Q at code size m(n). An EF proof of that
translation of size t can be transformed with polynomial
overhead into an EF proof of Q's n-bit translation:
the proof of the local assertion
R_s(tag(x),f_Q(tag(x)))⇒Q(x) is a fixed PV proof and
has polynomial-size EF translations. The literal tag
substitution has polynomial size. Thus any superpolynomial
EF lower bound for Q's translations transfers to a
subsequence of correctness translations for f_Q.

This is a **barrier** to proving PV1 nonproof of L_s by
showing superpolynomial EF proof difficulty for one selected
refuter. Conditional on existence of a provably correct
refuter and a suitable hard true universal Q, one can
manufacture another, extensionally identical refuter with
that hard correctness family. Consequently hardness of
one implementation can coexist with bare PV1 proving L_s.
The construction is exact for the actual native machine
table and is especially relevant to concerns about changing
representations. It does not assert existence of such Q's
EF lower bound unconditionally.

### Specialization to proof-system reflection

Take Q(x) to encode, for parseable x=(π,a), the soundness
instance of any polynomially verifiable propositional
proof system P: if π is a valid P-proof then its conclusion
is true under a. For invalid pair encodings Q is true.
The universal closure is the usual reflection principle
RFN(P). Theorem C gives

    Correct_s(f_Q) ↔ Correct_s(f) ∧ RFN(P).

If P is sound, f_Q is extensionally f on all standard
inputs. If PV1 cannot prove RFN(P), it cannot prove
Correct_s(f_Q). If EF cannot polynomially simulate P,
then polynomial EF proofs of P's reflection tautologies
are impossible (reflection-to-simulation theorem), so
the same obstruction transfers to the tagged correctness
family under the ordinary resource bounds/encoding.
The existence of an actual f or a sound P with this
simulation separation is not asserted. Even EF lower
bounds for guard families do not imply L_s nonproof
because a different selector can avoid the artificial
gate.

Sources on reflection and simulation:
[Cook, Feasibly Constructive Proofs](https://www.karlin.mff.cuni.cz/~krajicek/cookpv.pdf);
[Krajíček, Bounded Arithmetic, Propositional Logic and Complexity
Theory, translations and reflection]
(https://www.cambridge.org/core/books/abs/bounded-arithmetic-propositional-logic-and-complexity-theory/translations-of-arithmetic-formulas/4943CEDC98FD80AB781B45ADA5A43E4D).
The standard unprovability of algorithm correctness by means
of a true but unprovable guard is familiar. The specialized
contribution here is the native legal tag with direct bit
projection, the exact conjunction equivalence and the
proof-size transfer for the project's refuter.

## 5. What this does and does not say about the main research goal

The earlier C1135 true-universal theorem is stricter than
a bare PV1 proof criterion. Even under the robust circuit
hardness hypothesis which makes R_s polynomially balanced,
and TFNP⊆FP, one only gets a *standard* correct refuter,
and a proof in U. Theorem A identifies the remaining
bare-PV1 obstacle: is *there any* PV-provably correct
selector? Theorem B supplies a canonical QBF target
independent of selector implementation, while Theorem C
rules out interpreting hardness of a deliberately chosen
refuter as resolving the existential gate.

This is consonant with prior work using witnessing
formulas to connect proof complexity and circuit hardness:
[Pich and Santhanam, Towards P≠NP from Extended Frege
Lower Bounds](https://eccc.weizmann.ac.il/report/2023/199/).
Their circuit-error witnessing axioms are not our specific
native fixed-time failure predicate. The refuter-complexity
program and the connections between proof-size and search
are not new (see also [Li, Li and Ren, Metamathematics of
Resolution Lower Bounds](https://arxiv.org/abs/2411.15515)).
Our incremental result is the canonical fixed-clock
quantified proof criterion, exact uniform/nonuniform
distinctions, and concrete native reflection-gate
obstruction (not a new independent complexity separation).

The strong new assumption one would need for the proof-size
route is a lower bound against the canonical quantified
formulas for every polynomial witness horizon, or another
obstruction to a **provably verified uniform** proof
generator. We have not shown that any standard EF or
TFNP separation implies it. The previously known result
that EF non-polynomial boundedness excludes individual
PV-provably correct SAT solvers (Oliveira Thm. 5.4)
concerns the opposite, P=NP-positive proof direction.
It cannot be repurposed as nonproof of a fixed lower bound,
and it cannot silently identify an existential nonstandard
machine sentence with a fixed standard solver's correctness
scheme. In particular a proof about one implementation or
a universal theory is not a proof about every formulation.

## 6. Verification and next step

Lean 4.26.0: 16 audited propositions, no sorryAx; abstract
native tag identities, guard logical equivalence and
reflection projection, and bounded totality/selector
soundness interfaces. Python: 131,557 finite controls,
including actual code serialization, roundtrip payload
decoding, projection, clocked one-step behavior, positive
and invalid literal certificates, and guard truth tables.
The prior native wrapper dependency is included unchanged.
We did not formalize the complete QBF proof calculus,
Herbrand theorem or reflection metatheorems in Lean.

A concrete next investigation is to exploit **canonical
quantified proof hardness rather than individual circuit
or algorithm hardness**: look for a dense reduction from
a standard proof-complexity hard search principle to the
canonical Q_{s,p,n} family, in a direction that preserves
witness-proof complexity and respects the actual native
clock. If that fails, distinguish a barrier from a mere
restatement. Another potentially valuable target is a
mathematical transfer from bare PV1 fixed-s nonproof to
a full object-calculus model of conventional D (the
C1130 internalization remains incomplete). Do not produce
new variants of global fast-SAT assumptions or claim
independence from P≠NP alone. No public repository changes.
