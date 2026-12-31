# R3437 — HJLM alone for constructive fixed EF lower-bound nonproof and natural exhibited P≠NP over IS₂¹

Two actual statements in the recognized **intuitionistic** bounded
arithmetic theory IS₂¹. The first removes the extra EF-optimality
premise in R3429 by working intuitionistically; the second uses
the actual historical signed deterministic SAT checker. Neither
is a proof in, or unprovability theorem for, classical PV₁/S₂¹.
Carefully distinguish literal intuitionistic negation from
the exhibited counterexample formula. No BRCP, PaidEscape,
unary hull or public push.

## 1. Strong witnessing, exact graph and conservation

Chen–Li–Oliveira, [*On the Unprovability of Circuit Size Bounds in
Intuitionistic S₂¹*, LMCS 21(3):26 (2025)](https://lmcs.episciences.org/16491),
[primary arXiv PDF](https://arxiv.org/pdf/2404.11841), Theorem3.6
(pp.26:11–12), restating Buss and Cook–Urquhart:
if IS₂¹ proves ∀x∃y φ(x,y) for an **arbitrary** φ, then FP
witnesses the outer existential standardly and there is a fixed
Σ₁^{b,+} graph ψ(x,y) for which IS₂¹ proves totality, uniqueness
and ∀x∀y(ψ→φ). Their theory uses intuitionistic logic and
positive Σ₁ᵇ-PIND, not full classical S₂¹. Ordinary fixed LPV
predicates may be expressed using the standard provably correct
bounded computation graph definitions. The analogous
semi-classical matrix translation (same outer ∃, replace only
its interior by Gödel–Gentzen translation) is discussed in
their §5 Corollary5.2 and is standardly equivalent; any resulting
graph implication is classically equivalent to the intended
one inside classical S₂¹.

For the first theorem below we use the **provable graph** clause,
not just the external FP witness, so the certification is
genuinely provably sound in PV. Classically S₂¹ extends IS₂¹
with same language and nonlogical axioms. Standard fixed
Σ₁ᵇ formulas admit the usual polynomially bounded witness/open
matrix form in classical S₂¹(LPV) (sharply bounded quantifier
exchange and bounded sequence coding); see [Buss, *Proof Theory
of Arithmetic* §§1.3.3–1.3.6](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf).
S₂¹(LPV) is ∀Σ₁ᵇ-conservative over ordinary PV₁; see
[Oliveira survey arXiv:2504.04416, §2.2.2](https://arxiv.org/pdf/2504.04416)
and [Buss's original treatment](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/Buss_Thesis.pdf).
These statements concern actual defining equations and proof
translations, not arbitrary true FP facts. We use standard
ordinary EF and formula encoding in the first theorem, for
which the checkers are fixed LPV functions; no historical
byte-level native soundness obligation is silently assumed.

## 2. HJLM alone excludes constructive fixed-degree EF lower bounds

Take exact Ψ_k=∀x∃ϕ≥x [Taut(ϕ) ∧ EF-LB_k(ϕ)] for
fixed exterior k, legal formula grammar and ordinary EF proof
length threshold |ϕ|^k (Oliveira 5.14's fixed-polynomial analogue,
survey §5.2.2). The original classical KP89 theorem is for
superpolynomial cap, not this result. Adopt precisely
Hsieh–Jain–Li–Mathialagan's
[*SNARGs for NP from Unprovability of Mathematical Theorems*,
ECCC TR26-098](https://eccc.weizmann.ac.il/report/2026/098/download/),
Definition4.27 and Assumption2 at its chosen fixed k for some
T⊇PV₁: no fixed NP verifier V(ϕ,τ), polynomial exact
certificate width, is both complete for infinitely many actual
EF-LB_k-hard tautologies and T-provably sound on all
accepted inputs V→EF-LB_k. Their Assumption3 instantiates
T=APC1[BPP,LWE,SXDH]; no claim this standard mathematical
assumption is established or implied by ordinary P≠NP.
Our theorem needs no extra EF optimality or p-boundedness.
It addresses the exact published no-provable-certification
premise, not its semantic-truth analogue.

**Theorem (external):** Under HJLM Assumption2 at k,
IS₂¹ does not prove Ψ_k. The same holds with only the inside
of the outer witness-existential double-negated as in CLO §5.
If additionally actual standard Ψ_k is true, then neither
Ψ_k nor its literal intuitionistic negation is provable
in IS₂¹. This is conditional independence of the fixed-degree
EF lower-bound sentence in that named intuitionistic theory,
not the original classical Oliveira 5.14 result, not D.

**Proof.** Assume a constructive proof of Ψ_k. Write its matrix
as legal ϕ≥x and absence of every valid bounded bad response:
B_k(x,ϕ,a) checks either a falsifying assignment or a real
EF proof ≤|ϕ|^k (guard checks as in R3429).
CLO Theorem3.6 supplies the actual graph ψ total, unique and
provably implying the **entire matrix**, rather than a finite
KPT roster which may stop early. In classical S₂¹, choose
the usual equivalent Σ₁ᵇ prenex bounded graph
     ψ(x,ϕ) ↔ ∃v≤t(x,ϕ) R(x,ϕ,v)=1,
with fixed LPV verifier R. Positivity restriction merely
subclass of Σ₁ᵇ; sharp nesting is handled by ordinary classical
Σ₁ᵇ prenexing. S₂¹ proves totality of the graph and
     ∀x,ϕ,v,a [Bound(v,x,ϕ) ∧ R(x,ϕ,v)=1
                  → Legal(ϕ)∧ϕ≥x∧¬B_k(x,ϕ,a)].
After explicit standard LPV definitions the latter is
universal-open, hence provable already in PV₁ by the
∀Σ₁ᵇ conservation. If the given proof used double-negation
translation only inside ∃, use its classical equivalence
inside S₂¹ before conservation. We do not remove any
double negation enclosing the outer existential.

For ϕ, certificate guesses unary threshold n≤|ϕ|, computes
x=all-ones n-bit word (not unbounded numeric exponent), and
a v satisfying the explicit R/bound graph for (x,ϕ).
Reconstruct grammar, order and witness framing; ensure
exact polynomial certificate width by zero-padding after
checked fields. All lengths polynomial in |ϕ|, since x fits
that length and bound/schema are fixed. No EF proof or
certificate of semantic absence of future KPT responses
needed. PV₁ proves soundness of V using the exact graph
implication; therefore T proves it as T⊇PV₁. Standard graph
totality gives ϕ for every n, with |ϕ|≥n; these are genuine
tautologies hard at cap |ϕ|^k. Infinity follows from unbounded
n. This contradicts HJLM.

There is even a stronger graph-to-generator observation:
by boundedness of the fixed total Σ₁ᵇ graph (or Parikh's
theorem applied in S₂¹), obtain a term bound on ϕ for all
x and bounded witness v. Thus S₂¹ proves the graph-open
total ∀x∃ϕ,v G(x,ϕ,v) with explicit polynomial word bounds.
By same conservation PV proves it. Herbrand in universal
PV gives finitely many pairs of FP terms with at least one
passing the actual open G. Pick first passing pair by an
ordinary fixed FP term (finite conditional choices), yielding
PV-provably satisfying G. In particular there is a uniform
PV function f with a PV proof ∀x[Legal f(x)∧f(x)≥x∧EF-LB_k(f(x))
∧Taut f(x)]. The range f(all-ones n), n≥1, is a P language
(enumerate all n≤|ϕ| and test exact output) with
a PV-provably sound NP certificate simply the paid unary n.
The first direct graph certificate proof did not require
this stronger normal form. PV proving an FP f with this
global correctness is the exact one-witness scenario
for which R1781 already observed contradiction to HJLM;
the intuitionistic witnessing graph removes the earlier-round
escape without hypothesizing this proof form for classical PV.
For a true Ψ_k, standard soundness of intuitive theory
excludes proof of ¬Ψ_k. HJLM alone does not imply Ψ_k true.

## 3. Unconditional one-query obstruction for exhibited negative historical D

Use the unchanged original signed conventional D from the
historical Paper I/NativeOuter2998:
    D = ∃ e,d [Legal(e,d) ∧ ∀ F,w ∃ Z Q(e,d,F,w,Z)].
d is positive internal unary degree, not exterior degree;
Q genuine first-terminal trace plus clock ≤(|F|+2)^d,
YES uses separate actual Val witness and NO excludes submitted
challenge; invalid query markers handled by the declared
guard. Its **exhibited classical negation** is
    N = ∀ e,d ∃ F,w [Legal(e,d) → ∀ Z ¬Q(e,d,F,w,Z)].
Use that exact prenex form. In standard classical arithmetic,
N is equivalent to ¬D and hence P≠NP via the established
standard interpretation. It is a natural counterexample
statement (every solver/degree has a challenge for which no
genuine signed record exists). In intuitionistic logic N
implies ¬D, but ¬D need not imply N. No proof of their
intuitionistic equivalence is asserted.

**Theorem (external):** IS₂¹ cannot prove N, even
unconditionally. Under standard P≠NP, N is true and standard
soundness excludes proof of its own literal intuitionistic
negation ¬N. Thus the natural exhibited P≠NP formulation N
is independent of IS₂¹ conditionally on P≠NP alone (both N
and ¬N unprovable). This is intuitionistic independence of
one exact standard-equivalent negative formula, not a theorem
that D and its literal intuitionistic ¬D are independent,
and not a classical PV result. Under P≠NP D itself is likewise
unprovable via soundness, but we do not infer ¬D unprovability.

**Proof.** By CLO Theorem3.6, a constructive proof of N would
give one fixed FP function W(E,1^d) returning the actual pair
(F,w), whose matrix holds on every standard legal code and
degree. Any fixed tuple encoding can be translated through
the actual standard historical marker/field checker. Use the
standard actual finite-stage self-specialization method of
ROOT3391/G3406: one fixed ordinary executable template stores
its own literal template label and d, reconstructs the exact
dense native code E_d via the same specialization constructor,
and regenerates W(E_d,1^d). The program on raw input F then
returns at this matching query YES iff the submitted
w passes actual Val(F,w), otherwise NO (default NO on
unmatched raw). It does **not** have w as additional input.
Self-reference uses literal source label/specialization,
not finding a fixed point of an arbitrary string map or
changing code after querying W. W is fixed FP, code length
poly(d) and actual computation/verification/ordinary native
compilation overhead polynomial in d+|F|. At the selected
matching query |F|,|w|≤poly(d) and actual elapsed T≤poly(d).
For all sufficiently large d, T≤2^d≤(|F|+2)^d.
If w valid, actual YES receipt carries w as separate witness;
if invalid, actual NO receipt satisfies Q even if F itself
SAT. This latter possibility is essential: only the submitted
challenge needs exclusion; no standard SAT decision/witness
search is needed. Malformed legal marked raw has no witness,
and unmarked query guarded branch is vacuous. Build genuine
actual first-terminal native trace and clipped clock (standard
external finite-program/receipt compiler as in ROOT3391/G3406,
G2004 and A2998). It passes Q at this very same E_d,d,F,w,
contradicting W's matrix. No earlier receipt exists in the
single-round source, so no circular replay. The ordinary
compiler's full arbitrary quine and intuitionistic witnessing
are mathematical prerequisites, not reconstructed in Lean
in this role.

The one-round mechanism is closely connected to previous
finite-source work and earlier intuitionistic literature
audits (R1316, R1731, G3325); do not claim a novel general
lower bound on arbitrary KPT round count. It does not extend
to classical universal witnessing: later challenges may
repeat F with a different valid witness after our NO, and a
single deterministic code cannot alter its earlier sign,
which is exactly the known obstruction. Negative translation
of a hypothetical classical proof puts double negation around
the witness existential; the strong constructive witnessing
theorem then no longer extracts W of the required form.
So there is no conversion from classical PV nonproof problem
to this easier exhibited intuitionistic statement.

## Mechanical scope

Constructive3437.lean: five principal logical kernels, four
axiom-free, other only ordinary propext/Quot.sound. No sorryAx.
Graph certificate trust, unbounded outputs, finite first valid
choice, submitted-witness signed branch and one-round
contradiction given actual receipt. No implementation of
full object-level witnessing/conservation, self-code compiler,
intuitionistic proof syntax or full historical checker proof.

controls.py uses the genuine historical native code, trace,
marker, Q packet and clipped clock for a concrete restricted
W inspecting one actual serialized unreachable transition
action and degree. Specialized sign leaves that observed
metadata unchanged, checked against final literal code.
This is a finite native one-query test, including SAT with
invalid submitted witness, malformed raw, and truncated Q.
It is not an arbitrary self-referential compiler or actual
intuitionistic proof/source extraction.

### Explicit fixed-point and resource clarification

Fix once a universal ordinary-to-native specialization constructor
G(p,d): it emits a literal legal native five-work-tape table for
the ordinary program p on inputs (p,d,F), with p and binary d
stored as static constants. Use an ordinary universal interpreter
compiled once to native code, preceded by finite routines writing
the constants and parsing literal input F. The dense transition
table serializer, padding and exact state enumeration are the
same fixed deterministic constructor for both uses; writing an
L-bit constant is O(L) states with fixed alphabet/tape count,
and the dense table length is polynomial in this state count.
This is the standard external effective compiler/template of
ROOT3391 §2 and G3406, not a newly checked native universal
compiler. It can be implemented with fixed polynomial overhead
in (|p|+log(d+2)) for emitting the literal code.

Let p be the **fixed** ordinary source that on (label,d,F)
(1) computes the literal bitstring G(label,d) by this ordinary
constructor (not by running the specialized machine),
(2) forms the physical unary degree, invokes the given fixed FP
W on that bitstring and degree, computes actual raw equality
and Val, and (3) halts with the specified sign. Now choose
E_d=G(p,d). On execution the supplied label is literally p
and d supplied by the specialization, so the code reconstructed
at step1 is exactly E_d, no appeal to equality of extensional
programs. The source p may contain source for the fixed constructor
G and W; G itself accepts arbitrary label bytes and does not
include p as an internal hardwired constant. In particular
there is no cyclic requirement for G to execute p or W while
constructing E_d. Universal simulation of this fixed p has
ordinary polynomial overhead in its actual elapsed/input;
constructing the unary degree and W runtime are polynomial in
d+|E_d|, with exponent depending on the fixed W/compiler
but independent of d. Since |E_d| polynomial in log(d+2)
(or harmlessly polynomial in d), at the matching raw input
|F|≤poly(d), all work is ≤d^C for one fixed C after coefficient
absorption. Take standard d sufficiently large *after* fixing
p, W and C, so d^C≤2^d. Neither input length exponent nor
choice of d itself changes p. If coding W expects a binary
degree rather than the explicit unary carrier, its input
can be translated by fixed FP and only decreases the size
bound. Output literal receipt built externally is allowed to
be poly(T,d,|E_d|,|F|), using actual elapsed T and clipped clock.
This is an external finite constructive argument, not an
object-theory proof of arbitrary compiler correctness.

Final controls stdout: 90 genuine same-code one-query cases;
24 YES, 66 NO (24 are actual satisfiable raw inputs with
invalid submitted witness), 18 malformed raw, aggregate 4,199,400
code bits, 27,804 Q bits, 90 actual elapsed transitions, 90
truncation rejections. Five clean principal Lean checks;
four axiom-free, one propext/Quot.sound only.

Representation clarification: Section 3's exact object sentence is the
historical `NativeOuter2998` signed-record Q presentation and its
displayed exhibited negative N. The paper's intrinsic literal
`BinaryTDec = closed(OrdinaryTDecFormula)` uses separate literal
clockedTerminal/Sat conjuncts; standard-truth equivalence does not
automatically imply proof-level equivalence in intuitionistic logic,
especially across the negation. This result is for N written using
the exact given Q checker under its standard intuitionistic LPV
definition, not an assertion that a negative proof of the different
literal closed formula yields N in IS₂¹. See G3438's independent
literal positive-side proof/interface review.
