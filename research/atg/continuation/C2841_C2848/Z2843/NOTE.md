# Z2843 — Cook–Reckhow reflection barrier, exact native verifier

## Direct ordinary route: exact known theorem and scope

Oliveira [Meta-Mathematics of Computational Complexity Theory](https://arxiv.org/pdf/2504.04416),
§5.1.2 equation(4), OP5.3 asks for every fixed standard LPV function
symbol g the nonprovability of its universally quantified SAT search
correctness, equivalently PV1 consistency with the relevant P≠NP
formalization; if P≠NP externally, nonprovability for each fixed g
already follows by soundness. It is not the opposite direction,
unprovability of P≠NP. Theorem5.4 (Cook 1975) establishes if EF not
polynomially bounded then no such PV-proof exists. The implication
is via propositional translation of a proof of soundness for the
failed-search proof checker, not an arbitrary EF size lower bound.
Given g, define failedSearch(g)(F,z) iff z=g(F) and z fails actual
native Val(F,z). This verifier always has the certificate g(F) for
an unsatisfiable F, and is sound iff g is a correct SAT search
function. CertifiedSim2843 verifies both directions, exact completeness,
and explicit output length bound over the actual historical RawParser.

When PV proves search correctness for a fixed g, Cook translation
of the universal soundness statement supplies polynomial size
EF reflection proofs, then specialize at the real certificate g(F),
evaluate fixed inputs, and derive the actual negated CNF using the
standard satisfaction encoding. Since g is FP and construction
uniform, each unsatisfiable F has an EF proof of polynomial size,
with exponent depending on g and the fixed PV proof. This is classical
and not claimed novel; see also [Krajicek 2012, A note on SAT algorithms
and proof complexity](https://www.karlin.mff.cuni.cz/~krajicek/sat.pdf),
Def1.1 and reflection-specialization results. In particular if EF
non-pbounded, that excludes provably sound fixed g even under the
P=NP truth scenario. Under P≠NP the same side is already excluded;
does not show PV⊬P≠NP. A lower bound of any one fixed degree is
insufficient without a priori upper exponent on that PV proof's
translation. A lower bound on restricted proof system (PC, resolution,
our MlogMinus) says nothing directly about EF proof lengths, since EF
can reason about those checkers without using their proof language.

Oliveira OP5.14 is specifically unprovability of **fixed polynomial
EF lower bound** statements, not proving an EF lower bound; Thm5.13
(Krajicek–Pudlak 1989) proves unprovability of a superpolynomial
sentence Ψ_EF via cofinal extension. Lemmas5.9–5.12 produce model with
every tautology admitting an EF proof and every represented length
below some external standard polynomial in common nonstandard n.
No uniform fixed exponent; hence cannot simply replace the
quasipolynomial bound in Thm5.13 by n^k (OP5.14). Nor follows from
this model a polynomial-time proof finder or conventional SAT decider.

OP5.8(a-d) concerns polynomial size, worst-case nondeterministic
circuits, average deterministic circuits, and stronger theories,
respectively, for Theorem5.6 (PS21 LO23). These are circuit lower
bound unprovability regimes, not EF simulation conditions.
Theorem5.16 (BKO20) says for some k, if no LPV h has PV-provable
almost-everywhere n^k deterministic circuit lower bound, then no
PV proof of fixed g search correctness. Its contrapositive uses
collapse from provable P=NP to all bounded levels and dWPHP,
then hard prefixes and PH collapse. Absence of true such h is a
different external complexity hypothesis; absence of proofs is the
metamathematical premise. Does not infer PV⊬P≠NP.
No currently established direct implication from credible extra
hypothesis to PV⊬P≠NP through these theorems: they concern the
other side or separate lower-bound problems.

## Exact representation obstruction for reflection

For arbitrary fixed FP CR verifier P and polynomial-time Boolean
predicate R, define the actual literal verifier guard(P,R):
empty proof reject; false::z uses P; true::z accepts exactly if F
is fixed satisfiable empty CNF and R(z)=false. This is a literal
syntactic construction, not proposed independence target.
The native marked empty assignment [true] witnesses F, checked.
Then:
- Sound(guard(P,R)) iff Sound(P) and ∀z R(z)=true.
- Complete(P) implies Complete(guard(P,R)).
- If R universally true, all accepted proofs are exactly false-tagged
  P proofs, so each minimal proof length is shifted by exactly +1.
  Explicit p-simulations are prefix and tail, with trivial cost.
- Given sound Q, any correct universal translator from guard(P,R)
  to Q implies ∀z R(z)=true. If base P transfers to Q, converse
  holds by composing tail. In particular correctness of the literal
  tail translator to sound P is equivalent to the universal guard.
- If R has one failure, the exact same z is a literal false-proof
  certificate and the fixed marked assignment is its countermodel.

Consequently standard p-equivalence, indeed near-identical actual
certificate spaces and exact minimal sizes, does NOT establish
provable reflection or provably correct transfer. At the mathematical
meta-level, if T is a sound effective theory with an explicit
polynomial proof checker for a sufficiently strong standard
presentation (e.g. PA with conventional encoding and checkable
induction), take R(z)=notProofT(z,⊥). Assuming consistency, standard
guard is p-equivalent to base. The trivial first-order derivation
of its soundness implies Con(T), so by Gödel-II T cannot prove
this soundness, despite standard simulation. This assumes an actual
appropriate T proof predicate and derivability conditions (and for
PV variant its feasible arithmetization); the Lean file does NOT
mechanize PA or PV Gödel-II, nor assert that an arbitrary native
predicate is one. The derivation uses only local tag case analysis
and a fixed numeral SAT witness; in ordinary T admitting these
native checkers by definitional extension, T+Sound(guard) thus
equivalent to T+Sound(P)+∀zR(z). Likewise T-provable correctness
of any translator to T-provably sound Q would prove guard
soundness. Nothing surprising about Gödel here; a classical
consistency-guard trick made exact for our actual raw CR syntax
and exact proof lengths.

This diagnoses why the preceding ordinary transfer lattice (standard
p-degree, size-degree, mixed characteristic depth) cannot be used to
identify provably sound systems or obtain a solver correctness proof
without an additional proof-sensitive construction. It is a negative
result about inference methodology, not PNP independence or a new
EF lower bound. Useful next target remains actual proof-sensitive
transformations rather than generic standard simulation or
metatheoretically circular reflector assumptions.

## Verification

GuardReflection2843 then CertifiedSim2843 use only actual archived
PaperII import (Std). 18 printed Lean endpoints clean,
4 axiom-free, no sorryAx. Scope is standard mathematical raw verifier
and explicit logic; PV proof translation and Gödel meta consequence
are external with stated prerequisites. No files outside this role
edited, no commits/push.
