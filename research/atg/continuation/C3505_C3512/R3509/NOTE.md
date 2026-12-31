# R3509 — Credible uniform cryptographic hardness gives consistency
# with almost-everywhere PSPACE circuit lower bounds in stronger theories

**New conditional application (external).** Under the ordinary
assumption that integer factoring is not solvable in uniform classical
probabilistic polynomial time (with bounded error, on all inputs),
there is a model of

    S₂¹ + sWPHP(PV) + U_FP

satisfying the Atserias–Müller 2026 number-sort **almost-everywhere
PSPACE circuit lower-bound scheme**. Here U_FP is every standard-true
universal closure of an ordinary quantifier-free PV formula.
The same holds with their EXP scheme, and for S₂¹ + APX₁ + U_FP
(with U_FP only in the ordinary, unexpanded language). This is
a direct combination of recent primary proof-theoretic results and
a familiar cryptographic premise. It is not an unconditional answer
to Atserias–Müller's open question, not a circuit lower bound in the
standard model, and not ordinary P versus NP independence.

## 1. Recent primary target (not our reformulated complexity sentence)

Atserias and Müller, *From Gödel incompleteness to the consistency
of circuit lower bounds*, arXiv:2604.25251v1, Apr 28 2026,
https://arxiv.org/html/2604.25251v1, proves in Thm1.2 unconditional
consistency of S₂¹ with the scheme EXP not subset P/poly. Their
§7 explicitly leaves open the corresponding **PSPACE** consistency.
Prop7.2 gives conditional results at named class-separation
assumptions (for S₂¹, PSPACE not subset P^NP_tt). Our application
does not reproclaim their theorem or the already-known Proposition.

We use their exact number-sort μ-formalization. For explicit universal
polynomial-space machine M₂ and fixed exterior c, μ^c_{M₂} asserts
that at every input length n>1 there is a circuit of size≤n^c
whose sections on each n-bit input encode the complete actual
halting computation of M₂. The checking formula speaks about the
circuit's individual truth-table bits, not a physically allocated
exponential truth-table input. Their io-μ^c_{M₂} says this holds
at cofinally many represented lengths. The exact almost-everywhere
lower-bound theory is

    L_PSPACE := { ¬io-μ^c_{M₂} : c standard natural }.

Analogous L_EXP uses their formally verified universal EXP machine
M₁. Use their literal universal machines, guards and length-sort
convention, rather than substituting a proxy NP predicate, alternate
compressed history or reinterpreted historical D.

Their Thm6.5(b) is the essential model-theoretic theorem: if a
number-sort sentence Φ is proved by the universal Σ₁^{1,b}-consequences
of U₂¹, and N⊨S₂¹+¬Φ, then N satisfies the **entire** L_PSPACE
scheme. Part(a) gives the EXP counterpart using V₂¹. Their
U₂¹ is polynomial-space reasoning, extending T₂ with second-sort
comprehension/length induction in the specified language. Their
§2.1 and §1 identify T₂ as a subtheory; in particular ordinary
number-sort universal bounded-existential theorems of T₂ qualify
for the indicated consequence class. By U₂¹⊆V₂¹ the same Φ
qualifies for the EXP result. We invoke their published theorem,
not equate the older project native SAT machine with M₂.
The theorem is stronger than just consistency transfer because
it applies to the **particular model** omitting Φ.

## 2. One concrete separating sentence from uniform factoring hardness

Jeřábek, *On independence of variants of the weak pigeonhole
principle*, 2007, https://users.math.cas.cz/~jerabek/papers/wphpvar.pdf,
Thm4.1 and Thm4.2/Cor4.4, proves:
- PV₁+iWPHP(PV) proves Legendre-symbol multiplicativity;
- if S₂¹+sWPHP(PV) proves this statement, factoring has a classical
  randomized polynomial-time algorithm.

Their proof of Thm4.1 uses an injective compression of three
distinct nonsquare cosets into two, contradicting weak pigeonhole.
The displayed result from Maciel–Pitassi–Woods on iWPHP
provability in T₂² is cited by Jeřábek §2, and the paper explicitly
states both surjective and injective WPHP(PV) are provable in
T₂² even with an oracle. Thus we can use a fixed number-sort
∀Σ₁^b consequence of T₂², and hence U₂¹:

    Φ_F := ∀m,a,b, m≥2 ∧ a,b<m →
             ∃u<m, tag∈{0,1,2,3}: W(m,a,b,u,tag),

where the literal PV checker W accepts
- tag0: 1<u<m and m mod u=0;
- tag1: u²≡a (mod m);
- tag2: u²≡b (mod m);
- tag3: u²≡ab (mod m),
with u<m required on root branches. For m prime the
multiplicativity conclusion (including zero) guarantees at least
one square among a,b,ab. For m=2 it is immediate. For composite
m, the definition of primality yields a proper factor. All modular
computations and bounds are ordinary FP; the four possible
tags give a fixed bounded existential matrix. Atserias–Müller §2.1 explicitly
allows the conservative Cook-PV language extension; if working
in Buss' smaller number language, use the usual provably Δ₁^b
PV graph definitions to express the witness matrix as Σ₁^b.
The number-sort reduct and the expanded model agree on Φ_F.
This is exactly
the total-search portion of Jeřábek's Thm4.2 after making the
guard and nontrivial divisor explicit, not a change of P≠NP.
It is a first-order number-sort universal Σ₁^b sentence
provable in T₂² and hence in the consequence theory required
by Atserias–Müller.

Let T_F = S₂¹+sWPHP(PV)+U_FP. Suppose T_F⊢Φ_F. We now verify
the true-universal extension step, not just cite the bare
Jeřábek result. Only finitely many standard-true extra
universal open axioms occur in a proof. By deduction and
classical logic, move those axioms into an alternative
existential witness for a violating instance of one of the
finitely many open matrices. Concretely if A comprises
∀z A_l(z), each A_l quantifier-free PV, then the proof in
bare S₂¹+sWPHP yields a sentence asserting for each input:
either the actual Φ_F witness exists, or there is an index l
and tuple z falsifying A_l. This is ∀x∃w with ordinary
Σ₁^b (in PV, open after explicit packing) matrix. The
alternative variable may initially be unbounded; Wilkie's
witnessing theorem applies to ∀∃ with bounded matrix
(Jeřábek Thm2.3), or first use Parikh for its fixed witness
bounds. No quantification over a truth oracle. Since every
A_l is actually true, no alternative falsifying witness
can exist in the standard model. The randomized polynomial
witnessing algorithm supplied by Wilkie therefore returns a
genuine W witness with the theorem's high standard success
probability on every input satisfying the guard. This is
the essential reason adding U_FP does not damage this
witnessing obstruction. The source's finite proof may use
arbitrarily many true open axioms but the extraction is
uniform and fixed after that proof.

For completeness the actual standard factoring reduction
from this witness finder is as follows (same primary Thm4.2).
Given integer m, handle even m, primality (ordinary AKS)
and perfect powers by the known standard algorithms.
Otherwise for odd composite m with at least two distinct
prime divisors, let G=(Z/mZ)^× and H={x²:x∈G}.
CRT gives r=[G:H]≥4 (for k distinct odd prime-power
components, exactly 2^k). G/H is an elementary abelian
2-group since each square coset has order dividing 2.
Pick the residues a,b uniformly and independently from
1,...,m−1. If either is a nonunit, its gcd with m is a proper
factor, because both are nonzero and <m. Conditional on both
being units, their cosets are independent uniform on G/H.
The residues a,b,ab are all nonsquares iff their cosets are
nonidentity and distinct (product nonidentity precisely when
distinct because exponent two). The number of such quotient
pairs is (r−1)(r−2), at least r²/4 for r≥4. Thus for
at least one-quarter of unit-unit pairs every root branch
of W is impossible; any correct W output is an actual
proper factor. Nonunit pairs already give a factor and
can only improve the lower bound. With uniform per-input
witnessing error ε<1/4, a single trial succeeds on at least
1/4−ε of all pairs (or (1−ε)/4 by conditioning).
Verify the output before accepting, repeat independently
to amplify, and recursively split to full prime
factorization in polynomial time (there are O(log m) prime
factors). Sampling can use finite rejection to obtain exact
uniform values with high probability or expected polynomial
cost; cap many attempts and charge their negligible failure.
This is a standard uniform randomized factoring algorithm,
not a circuit/advice family or an assumption about quantum
hardness. The conclusion contradicts uniform classical
probabilistic factoring hardness. Consequently T_F⊬Φ_F.

The number-theoretic and proof-theoretic ingredients just
described are Jeřábek's prior work; the new application is
to the recent Atserias–Müller almost-everywhere circuit
consistency theorem, including all ordinary true universal
axioms.

## 3. Main conditional consistency theorem and strengthened theory

By classical completeness, under uniform randomized
factoring hardness there exists a number-sort model N of
T_F+¬Φ_F. In particular N⊨S₂¹+¬Φ_F. As Φ_F is a
universal Σ₁^b theorem of T₂²⊆U₂¹, Atserias–Müller
Thm6.5(b) applies directly to this same N, for every
fixed standard c. Hence:

    T_F + ¬Φ_F + L_PSPACE + L_EXP  is consistent.

This is one model of the entire two schemes simultaneously,
not a separate countermodel for each exponent, and does
not assume either lower bound is true in the standard
model. The added ¬Φ_F (a false arithmetic totality certificate
failure) describes the actual separating model. Since
T_F contains S₂¹ and sWPHP plus U_FP, this strengthens the
theory in the recent §7 problem, conditionally on a
familiar premise. In particular no theory contained in
T_F can prove any corresponding io-μ upper statement
at a fixed exterior c under the factoring premise.

For the ordinary LPV part this includes APC₁ (PV₁ plus
dual/surjective WPHP) and S₂¹ with that scheme. For the
new APX₁ theory of Chen–Li–Oliveira–Williams, *A Theory
for Probabilistic Polynomial-Time Reasoning*, corrected
Dec2026 v2 https://arxiv.org/html/2602.09302v2 Cor5.10:
all its LPV-sentences are consequences of APC₁, with the
language difference stated in that result. Let
T_APX=S₂¹+APX₁+U_FP, now in the expanded APX language,
but U_FP refers ONLY to ordinary LPV. If T_APX proved
the LPV sentence Φ_F, use finitely many S₂¹ and U_FP
axioms and move them to antecedents by deduction. This
would be an ordinary-LPV implication provable in APX₁.
Cor5.10 transports it to APC₁, so T_F would prove
Φ_F, contradiction. Therefore choose a model of
T_APX+¬Φ_F; its ordinary LPV reduct is a model of S₂¹+¬Φ_F
and again AM Thm6.5 gives both schemes on that reduct,
hence on the same expanded model for these LPV
sentences. No assumption of approximate counting
exactness in arbitrary models; no transfer of the
entire true-universal theory in the *expanded* APX
language. This is a genuine application of the two
2026 primary results together, not a new APX axiom.

## 4. Standard alternatives and exact limits

A second standard premise suffices without relying on
hardness of factoring: **uniform randomized collision-resistant
hash functions** compressing m input bits into m−1 output
bits (or any polynomial stretch of this compression).
Define the ordinary universal family of PWPP collision
search problems: input actual Boolean circuit C with
published input/output arities m,m−1, find distinct
length-m words x,y with C(x)=C(y). Put malformed guard
as trivial response. Evaluation and collision checking
are FP, witness width bounded by the actual description
(including physical arity descriptors). iWPHP(PV) for
the fixed circuit evaluator is provable in T₂², with
a=2^(m−1) represented by the paid ordinary circuit/word
size; the 2a to a compression gives collision. Thus the
number-sort universal Σ₁^b totality is again a theorem of
U₂¹, and under the stated ordinary uniform randomized
collision-hardness premise it is unprovable in T_F by
the same true-universal Wilkie argument (an all-input
collision finder defeats the valid generated hash family
with its standard probability guarantee). An alternative
compression m'→m with m'>m can restrict fixed extra input
bits to obtain the one-bit compression case; any collision
lifts to the original distinct strings. This alternative
also gives the exact same conditional model theorem.
Do not confuse PWPP (weak-PHP collision search) and PPP.

More generally the same AM application works if any
ordinary ∀Σ₁^b total-search theorem of T₂ has no FP
witness algorithm: for S₂¹+U_FP use the same finite
deduction/Buss witnessing. Known sufficient condition is
PLS not contained in FP via the standard PLS totality
theorem of T₂¹ (Buss–Krajíček). This is an alternative
open natural search-class separation, not an implication
of CRHF, and not asserted to follow from P≠NP. One may
also lift to T₂¹+U_FP if PWPP is not polynomial-time
search-reducible to PLS, applying the ordinary
Buss–Krajíček PLS witnessing after eliminating the true
open alternatives. PLS local optima and PWPP
collision search are not known to coincide. These
are examples of the direct general logical lifting,
not new separation results for total-search classes.

**Uniform versus nonuniform distinction.** If we assumed
factoring hard even for polynomial-size nonuniform
circuits, then NP⊄P/poly would already follow by the
ordinary search-to-decision reduction for bounded NP
witnesses: if NP had polynomial-size circuits, take a
SAT circuit roster for all polynomially many query
lengths up to a fixed polynomial cap, run prefix
self-reduction to factor, producing a polynomial-size
witness circuit. Same for nonuniform collision-resistance.
That would already imply PSPACE⊄P/poly in the standard
model and at least the non-io lower scheme consistency
with any sound T would be trivial. The present premise
is ONLY uniform classical probabilistic factoring
hardness, which is not known to imply those nonuniform
lower bounds. We make no claim that it is logically
independent of the AM Prop7.2 premise. The actual
conditional construction produces a model with even
the **almost-everywhere** represented computation
lower-bound scheme, without requiring *standard*
almost-everywhere nonuniform lower bounds.

This also clarifies why the method does not settle the
central NP consistency problem or conventional P≠NP
nonproof. The AM transfer relies on actual deterministic
polynomial-space computations represented in circuit truth
tables, from which their strong-theory witness
machines can be simulated. An NP language's small
decision circuit is not automatically such a complete
deterministic polynomial-space computation or an
all-model proof of T₂ total search. Replacing PSPACE
with NP therefore needs a new proof-level lifting
theorem; do not import it from standard Karp–Lipton
class collapse. Uniform factoring hardness already
implies P≠NP standardly, which trivially gives the
*truth-side* nonproof of ordinary P=NP in sound theories,
not nonproof of ordinary P≠NP. No such latter conclusion
follows here. Under the nonconsensus alternate standard
truth PSPACE⊆P/poly (compatible with uniform hardness as
far as known), a standard fixed-degree μ upper bound
exists by AM's usual bit-computation argument; that
particular io-μ sentence would then be true but
unprovable in T_F while its negation is false,
giving conditional two-sided independence of that
upper statement. This is not a preferred credible
premise or a result about NP.

## 5. Scope and reproducible finite verification

Factor3509.lean verifies actual tagged modular
witness check, nontrivial divisor on a triple of
nonsquares, exact quotient pair inequality
r²≤4(r−1)(r−2) for r≥4, whole nonunit/unit-pair
inequality, and the logical removal of a false
alternative to a true universal axiom. These are finite
elementary sublemmas, not a Lean formalization of Wilkie
witnessing, U₂¹ or AM's theorem. The CRT square-class
counting and factoring reduction are external classical
math with primary literature. controls.py tests actual
odd composite moduli, counts real units, squares,
bad pairs, immediate gcd cases, and exhaustively checks
actual old raw Val on the tagged witness relations for
small fixed inputs. Raw fixtures use explicit blocker
clauses forbidding invalid witness tuples (small finite
truth table), not a universal polynomial-size circuit
compiler or evidence about cryptographic hardness.
No assumption-tested claim.

**Final checked receipts.** Five new named Lean principal checks
(1 axiom-free), ordinary axioms only; no sorryAx. Controls3509
actual historical RawParser accepts raw6511 / witness7 physical
bits for a factor and rejects changing its tag to a false root.
Python tested nine odd composite moduli, 28064 nonzero residue
pairs, 4608 triple-nonsquare pairs of units, 17504 immediate
gcd pair cases (quotient-size sum40). Six literal native raw
tagged witness formulas, 576 actual Val tests, 36 accepted
assignments including eight forced factor receipts on bad pairs,
66588 total marked raw bits. The witnesses are deterministic
finite fixtures; they provide no evidence of cryptographic
security or proof-theoretic novelty of Jeřábek's reduction.
Replay from repo root:

    python research/atg/continuation/C3505_C3512/R3509/controls.py
    bash research/atg/continuation/C3505_C3512/R3509/replay.sh Factor3509 Controls3509

No public push. All proposed AM consistency schemes and
provability/complexity consequences are external mathematical
corollaries, not Lean object proofs of S₂¹ or U₂¹.
