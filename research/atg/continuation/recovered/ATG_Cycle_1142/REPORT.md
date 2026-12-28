# ATG Cycle 1142 — protected reserve criterion and bounded-induction collapse

## 1. What the protected reserve actually requires

Let M model bare PV1 and A_1,...,A_r be M-coded tautologies with
a common polynomial length window. The C1141 model-extension target
can be expressed in one simultaneous finite-variable forcing type.
Introduce bounded witness constants a_i. Add to PV1+Diag(M):
- not A_i(a_i), for every i;
- A_j(t(a_1,...,a_{j-1})), for every j and every PV term t with M
  parameters (including the standard truncation/encoding function
  for a legal assignment of A_j).

These are open formulas in the extended language (the evaluations of
the named propositional formulas are PV predicates). For a model N of
the type let M_j be the PV hull of M and a_1,...,a_j in N. Because PV1
is universal each M_j models it. All earlier challenge computations
and evaluation facts remain absolute along the inclusion chain.
M_{j-1} regards A_j as tautology by the second group of constraints,
and M_j falsifies it by the first. Importantly, **no separate
proof-exclusion constraints are required**: if M_{j-1} contained an
EF proof of A_j it would persist into M_j, and PV1-provable EF
soundness there would contradict its falsifying assignment. The
extensions can be taken cofinal as the finitely many added strings are
bounded by a length marker in M, and every finite PV term has a length
bound in M (with its M parameters).

For any finite selection of prefix terms, the required non-refutation
is the nonexistence in M of an EF proof of the packed formula
    OR_i A_i(p_i) OR OR_{j,t} not A_j(t(p_<j)).             (*)
Here p_i are independent blocks of symbolic assignment bits, and terms
are represented by circuits; use circuit-Frege/EF equivalence and
extension definitions, not exponential unfolding. The variables,
length guards, and M constants must use the same fixed encoding.
If an internal EF proof of (*) exists, any model N of the type
contradicts its soundness. Conversely, if there is no model of the
type, compactness gives a finite contradiction from PV1, the atomic
diagram, and finitely many of the constraints. Regard the finite
parameters as free variables and universalize the implication from
the diagram facts. The PV1-to-EF translation, with its provably correct
proof-generator for this fixed first-order proof, then specializes the
parameter bits to their M values and proves (*) internally in M.
This is the standard Krajicek–Pudlak proof of the one-formula
extension lemma applied to a finite conjunction of open constraints.
(For strict encodings, the finite formula includes the guard circuits;
failure of the type translates with the same guards.)

Thus non-refutation of every packed finite (*) is an exact
protected-extension criterion. Individual EF hardness and even joint
disjunction hardness do not establish it; the extra negative
substitution terms are essential. Same tautology copies fail because
the earlier witness itself is a permitted t for a later copy.
The model-theoretic step is classical compactness, not a claim that
the relative hardness follows from EF non-p-boundedness. The
C1141 reserve proof remains open in that generality.

## 2. A different bridge bypasses the adaptive extension requirement

Let U be the conventional fixed-degree search-SAT nonuniform circuit
upper bound (or even the weaker unbounded circuit size assertion):
for every length marker n there is an internally coded circuit C
such that for every appropriately framed F,a of lengths <=n,

    Sat(F,a) -> Sat(F,C(F)).

The circuit may vary with n. No uniform circuit generator, or
provably correct named solver, is assumed. Correctness of the
verifier itself and circuits' total evaluation are PV facts.

**Local truth-elimination theorem (meta-level).**
Every model M of PV1+U is a model of T2(PV), i.e. it satisfies every
bounded-formula induction instance. This holds without any fixed
polynomial size bound on C provided M contains such a circuit for each
window. In particular if a theory T extending PV1 proves U, then T
proves all the T2(PV) induction axioms.

Proof, fixing an external bounded formula phi(x,p), arbitrary model
parameters p, and an arbitrary model bound b for the induction
variable x:

1. For the finitely many terms and bounded-quantifier dependencies
   in phi, construct an initial uniform length bound for every
   possible tuple occurring in its evaluation for x<=b. This is
   a standard structural bound from the polynomial bit-length
   majorants of the fixed PV terms. Quantifier bounds may depend on
   previously bound variables; use the larger length bound to pad
   the witness search, while retaining the exact numeric inequality.

2. An innermost formula of the form exists y<=t(z) R(z,y), where R
   is open PV, has a feasible Cook–Levin map F(z) and feasible
   witness lifts/projections. This is the usual formalizable
   NP-completeness of SAT; it is valid in M. Pick C using U at a
   single length bounding all F(z) on the relevant box. In M,
   uniformly on that box,
       exists y<=t(z) R(z,y) <-> Sat(F(z), C(F(z))).
   The right side is an open PV predicate with the additional
   fixed parameter C. Conversely for a universal quantifier use
   the negation of a search for a counterexample. Atomic formulas
   and Boolean combinations remain open.

3. Replace that innermost subformula; repeat. The next search
   has the previously chosen circuit as an ordinary fixed
   parameter, and hence a new length bound may be required.
   U provides a new circuit on that larger window. The number
   of such operations is finite (depends on the external
   formula syntax), not an internal unbounded recursion.
   For branch subformulas choose their circuits separately.
   Obtain an open predicate psi(x,p,C_1,...,C_s) which agrees
   with phi uniformly for every x<=b in M. It need not agree
   beyond b, and the circuit list can depend on b and p.

4. PV1 proves ordinary induction for quantifier-free predicates
   with parameters, equivalently its bounded form (this is the
   standard feasible binary-search induction). Apply it to psi
   on [0,b]. If phi(0) and all steps phi(i)->phi(i+1) for i<b
   hold, the same holds for psi, so phi(b) holds. As parameters
   and b were arbitrary, the bounded induction axiom for phi
   holds in M. Since all external formulas phi were arbitrary,
   the conclusion follows. No uniform truth predicate for
   unbounded formula complexity was assumed.

The key is **local equivalence with a shared parameter throughout
the induction interval**, not global P-time definability. A
different circuit for each x would not suffice. This avoids the
adaptive KPT proof-normalization and protected-reserve barrier.

C1139's nested Parikh meta-bridge, with its previously recorded
native compilation and object-calculus audit qualifications, states
that a T-proof of the exact conventional terminal-record sentence
D yields a T-proof of a fixed-degree U. The local theorem composes
with that bridge:
       T |- D    =>    T proves T2(PV).
Here T is any theory considered by C1139, i.e. universally closed
bounded axiom schemes in the suitable PV expansion. It is not being
asserted that the implication D -> U is provable internally by T+D.
For any sound T in the interval PV1 ⊆ T ⊆ T2(PV), a proof of D
would force equality T=T2(PV).

In particular:
       P=NP (standard truth) + T != T2(PV)
          => D is independent of T.
Proof: D is true, so T cannot prove not D; a proof of D would collapse
T to T2, against the extra hypothesis. This is a conditional
independence statement, not a proof of the extra separation.

## 3. Concrete classical proof-complexity sufficient hypotheses

We can replace the abstract separation by familiar, independently
studied conjectures.

- EF does not polynomially simulate Jeřábek's WF: T2 contains
  S2^1(PV)+dWPHP(PV) (BT), which proves WF soundness. If PV1 or
  S2^1 proved D, Section 2 forces it to prove WF soundness. The
  Cook translation and ordinary specialization of reflection
  then show EF simulates WF, contrary to the hypothesis. Thus
  **P=NP and EF not simulating WF imply conventional D independence
  of both PV1 and S2^1.**
- Equivalently as a sufficient condition, an EF-pseudo-surjective
  polynomial-time generator g forces unprovability of dWPHP(g)
  already in S2^1(PV) (Krajicek, *Proof Complexity Generators*
  Theorem 3.4.1). This is inconsistent with the collapse in
  Section 2. His Theorem 3.3.4 supplies such a generator if EF
  does not simulate WF. These implications are classical; the
  new composition is with the exact native sentence D.
- A concrete algebraic route: Jeřábek Proposition 2.15 gives
  WF polynomial simulation of UENS_p (Unstructured Extended
  Nullstellensatz over any fixed prime p). Thus if UENS_p has
  a superpolynomial proof-size advantage over EF on some
  Boolean polynomial contradiction family (standard encodings),
  D independence follows from P=NP. That is an explicit
  algebraic proof-complexity hypothesis relevant to ATG; merely
  having an algebraic representation of a contradiction is not enough.
- More generally, let P_T capture the universal consequences of
  T and Q be a proof system with T2-provable soundness. If
  P_T does not p-simulate Q, T!=T2, giving the same independence
  implication. For example, if a system with T2-provably sound
  proofs is polynomially bounded while EF is not, this separates
  T2 from PV1/S2^1. Under P=NP the existence of a polynomially
  bounded Cook-Reckhow system is standard, but its soundness
  need not be provable in T2. Do not conflate.

The auxiliary hypotheses are unproved and their joint truth with
P=NP is not established. Unlike the withdrawn unrestricted
CK-advised-EF premise, no logical incompatibility with P=NP is
known from the cited results; do not present them as counterexamples
to P=NP or unconditional independence. In particular, **ordinary
EF non-p-boundedness alone has not been shown to imply
EF fails to simulate WF or another T2-sound system.** The next
missing proof is precisely this connection or a direct proof of
T!=T2 under the original intended assumption; it is more sharply
targeted than proving a reserve for arbitrary adaptive SAT circuits.

## 4. Prior-art and source audit

- The general idea of using locally correct circuits to obtain
  quantifier-free induction is present in Atserias–Buss–Müller,
  *On the Consistency of Circuit Lower Bounds for Non-Deterministic
  Time*, 2024/25 journal version, p.5, for a different second-order
  NEXP setting. The present argument uses ordinary bounded formulas
  in PV and the exact conventional terminal-record statement. No
  claim of independent novelty without further review.
  https://mathweb.ucsd.edu/~sbuss/ResearchWeb/NexpPpoly/consistency-full.pdf
- Cook–Krajicek, *Consequences of the Provability of NP ⊆ P/poly*,
  pp. 1355–1357, defines the precise search circuit upper bound,
  gives feasible decision-to-search and KPT.
  https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf
- Thapen et al. APC/CPLS exposition confirms PV quantifier-free
  ordinary induction (via binary search).
  https://users.math.cas.cz/~thapen/APC_CPLS.pdf
- Krajicek, *Proof Complexity Generators* (2025), Theorems 3.3.4,
  3.4.1, 3.5.1, §4.2, on EF/WF, generator pseudo-surjectivity,
  model extensions and feasible disjunction.
  https://www2.karlin.mff.cuni.cz/~krajicek/k4.pdf
- Oliveira Lemmas 5.9–5.10 and preceding PV-to-EF translation:
  https://arxiv.org/pdf/2504.04416
- Jeřábek, *Dual weak pigeonhole principle, Boolean complexity,
  and derandomization*, Cor. 2.13 and Def. 2.14/Prop. 2.15.
  https://users.math.cas.cz/~jerabek/papers/wphp.pdf
- A second accessible source repeating the overly broad EF/SAT
  circuit nonproof sentence is Müller–Pich 2017/2018, p.7.
  Its cited source [18], Krajicek's 2012 *A note on SAT algorithms*,
  Cor. 2.2 establishes the **fixed-algorithm** consistency scheme,
  not the circuit sentence. Thus this does not repair the C1139/1140
  literature gap.
  https://users.ox.ac.uk/~coml0742/papers/wclbs.pdf
  https://www.karlin.mff.cuni.cz/~krajicek/sat.pdf

## 5. Checks
Lean 4.26.0 checked 6 theorem declarations and 2 recursive definitions
plus syntax type with no sorry: bounded existential/universal search
elimination, nested formula evaluation via abstract existential oracle,
bounded induction transfer, earlier proof-free preservation, and
proof simulation obstruction. `python controls.py` passed 15,500
finite nested-quantifier/local-search checks.
These check semantic logic and finite analogues, not the full
first-order PV proof calculus or the native C1139 meta-bridge. No
GitHub push.
