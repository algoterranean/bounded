# ROOT3599 — ordinary independence under iterated-log rate simulations, not an exact exponential-class collapse

## Statement (external mathematical proof)

Fix a standard i≥1. D is the unchanged original ordinary internally
quantified, signed SAT total-decision sentence with real historical
terminal/clock/witness records, using the exact LPV translation of
G3414/G3422/A2998. Let E_0(x)=x and E_(h+1)(x)=2^(E_h(x)), and let
L_h be h-fold log base 2 on sufficiently large inputs (finite small
inputs receive harmless constants). Define, for h a fixed ordinary
nonnegative integer,

    R_h = union over c≥1 DTIME( E_(h+1)((L_h(n))^c) ).
    R_* = union over fixed h≥0 R_h.

Ceilings, constant factors, finite inputs and fixed polynomial universal
simulation overhead are absorbed by increasing c (and h=0 covers ordinary
exponential time). R_0 = EXP. For example R_1 contains deterministic time
2^(2^((log n)^c)), R_2 contains time
2^(2^(2^((log log n)^c))). These are time classes, not standard named
complexity collapses; their bounds are still below genuine
2^(2^(n^epsilon)) rates for every fixed positive epsilon.

**Theorem.** Suppose EXP^{Σ_i^P} ⊆ R_* (or merely that the one fixed
compact universal adaptive oracle output-bit language K_i of G3422 is in
R_*). Then T₂^i plus the true universal closures of its fixed bounded
Σ_i^b/Π_i^b formulas cannot prove ¬D. If additionally P≠NP, standard
soundness gives nonproof of D, so D is independent of that named theory.
This holds for i=1 and consequently PV₁ and S₂¹ (in the existing exact
ordinary-language presentation). Under the rate hypothesis for each
fixed i, full T₂ with the corresponding true bounded axioms is covered
by the finite maximum proof level. No PA claim.

Unlike G3422, no equality EXP^{Σ_i^P}=EXP is needed: the rate bound
allows deterministic simulations well beyond ordinary exponential time,
with no need for a separate isolation hardness assumption. This is an
implication-wise weakening; strict separation between the unrelativized
hypotheses is NOT known or asserted. This remains a very strong,
nonconsensus deterministic upper bound; it does not follow from
P≠NP, NP≠coNP, PH noncollapse, or mere failure of ETH.

**Contrapositive proof-strength barrier (no P≠NP premise):** a proof of
ordinary ¬D in the named T₂^i extension would imply that K_i is outside
EVERY R_h, and hence EXP^{Σ_i^P} is not contained in R_*. Thus the
previous G3422 consequence EXP^{Σ_i^P}≠EXP is strictly strengthened
at the level of the excluded time scales, not a new unconditional
complexity separation. All stages of an arbitrary finite extracted
source, including its reading of actual previous physical records,
are paid. No special geometric query grammar is imposed.

## 1. Elementary rate calculus

Use the arbitrary large *ordinary* degree subsequence d=E_(h+1)(s),
s an increasing ordinary integer. Then log₂d=E_h(s). Set

    B_c(s)=E_h(s^c).
    A_c(s)=2^B_c(s).

The important distinction is that d really is the physical unary
degree length; the compact description uses binary d of length
E_h(s)+O(1). The cost of generating the degree carrier is at least d,
and A_1(s)=d exactly. No binary degree is substituted in the matrix.

For fixed c,a,b, any fixed polynomial in B_c(s) is bounded by B_C(s)
for some fixed larger C. Also any fixed polynomial in A_c(s) is
bounded by A_C(s). For h=0 this is elementary polynomial reindexing;
for h>0 take one log and use the induction H_k(s^a)^b≤H_k(s^C)
and constant factors absorbed by increasing C, or repeatedly compare
s^C to s^a and its fixed multiples. More explicitly, for h≥1,
E_h(u)^b = E_1(b E_(h-1)(u)); for h=1 b u≤s^(a+1)
eventually, and for h>1 E_(h-1)(s^C) eventually dominates the fixed
multiple b E_(h-1)(s^a), by the preceding comparison (increase C).
Sums/products of finitely or A_c(s)-many A_c(s)-time computations
remain bounded by a fixed larger A_C(s).

If the universal compact simulator runs in R_h and a compact
query has length m≤B_c(s) (or any fixed polynomial thereof),
then L_h(m)≤s^C and its deterministic running time is
bounded by A_(C*c0)(s), where c0 is the one fixed exterior
simulator exponent. This also works at h=0 with L_0 identity.
The key is conjugacy by the h-fold log, so finite composition
only multiplies standard exterior exponents. It does not add
another tower height. In particular

    2^B_c(s) ≤ 2^d ≤ (|F|+2)^d

for all sufficiently large s, because s^c ≤ 2^s and
B_c(s) ≤ E_h(2^s)=E_(h+1)(s)=d. Increase the exponent at any
finite stage to absorb overhead, then choose s after all constants
known. This pays the actual original internal degree bound.
TowerRate3599 checks the exact finite integer identities,
monotonicity, work product, and final physical clock inequalities.
The elementary eventual comparison of a fixed power with 2^s
and external resource-theoretic reasoning are not Lean formalized.

## 2. Fixed oracle simulator and whole actual source

Use G3422 §§1–2 as the previously established logical/external
construction: expand LPV by all fixed polynomial-time adaptive
Σ_i^P oracle transducers, U_i is their full standard-true universal
open theory. It entails named T₂^i and the corresponding
true-universal bounded axioms via syntax truth+Skolem functions,
and actual adjacent successor counterexample bisection. This
does not presume U_i conservative or induction over new symbols.
The standard facts are due to the usual bounded arithmetic
witnessing/interpretation theory; see Buss,
[Proof Theory of Arithmetic](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf),
§§1.3.3–1.3.7, and Oliveira,
[Meta-Mathematics of Computational Complexity Theory](https://arxiv.org/abs/2504.04416).
Classical universal Herbrand extraction uses only finitely many
terms/symbols in one proof.

The fixed K_i is the actual G3422 universal deterministic oracle
run bit language: literal p,M; binary d; unary log cap ell; compact
bit/length index and mode; run p on actual unary d (legitimate
malformed/timeouts have default); simulate M with genuine
Σ_i^P oracle, pay query/output writing, return actual output bit
or length bit. This language itself lies in E^{Σ_i^P} with
polynomial universal overhead, hence EXP^{Σ_i^P}. It is
EXP^{Σ_i^P}-hard by standard polynomial padding: for an oracle
machine bounded 2^{|x|^a} on x, use a fixed generator for x
(encoded within input/program), unary cap poly(|x|), and constant
output coordinate. R_h closed under fixed polynomial change of
input length since L_h(poly(n)) ≤ (L_h(n))^C eventually. Thus
a bound on K_i is equivalent to the class premise. No oracle
answers are guessed independently: K_i represents the bit
of one deterministic adaptive run. We do not conflate arbitrary
NP witness retrieval with selection of a globally lex maximum.

Fix a finite extracted source W for ordinary ¬D, use the same
literal self-specializing native code template from G3422/G3414:
E_d rebuilds its own actual literal code, unary degree d, and
evaluates each first-occurrence challenge context in order;
on that encountered raw input, returns the true SAT sign
computed using a fixed FP^NP SAT search routine via K_i,
then retains its actual verified witness separately if positive.
To compute subsequent contexts, reproduce the actual same
native terminal execution and whole physical receipt for all
earlier first-occurrence keys, including the entire clipped
clock. Earlier execution always stops at first matching stage,
so recursion strictly descends the fixed stage index. Repeated
raw keys reuse the exact same real receipt, malformed marked
raw gets genuine NO and unmarked guard remains vacuous.
Off-roster behavior is not claimed a standard polynomial SAT solver.

Universal interpreter cost: if prior generated argument tuple
and its generator take A_c(s), the fixed polynomial-time oracle
symbol has time/output length at most a fixed polynomial in
A_c(s) with oracle. Choose ell=B_C(s) (unary, fully materialized)
as actual log cap for generation and full oracle execution,
so all K_i inputs, including binary d, compact output index
and ell, are bounded by B_C(s). The assumed deterministic
R_h interpreter evaluates every output coordinate in A_C'(s).
There are at most A_C(s) output bits, so enumerating all of them
and exact framing still takes A_C''(s). This is a uniform
deterministic physical output routine. Finite term composition
follows by induction using §1, not by a general class closure
under unbounded adaptive nesting.

Induct over finite source rounds and expression depths, as in
G3422. Context regeneration, truth search, actual native code
compilation and physical simulation, full receipt (including
all physical cells and clock) and verification all cost some
A_C(s), with one fixed C after the finite proof is fixed.
Actual record size is polynomial in physical elapsed, input,
code and degree, so is within another A_C'(s). The original
internal degree is d, and §1 pays every real elapsed below 2^d.
Therefore all actual selected replies pass Q, including
any deferred challenge w (if NO, truth actually UNSAT;
if YES, separate actual valid mark). Contradiction to W.
This uses the complete original signed Q and original same-field
translation directly. G3590 additionally provides the verified
all-UOpen canonical paid-time representation: if that interface
is used, the actual T is still physical length t and full Z
can be reconstructed. No reliance on unverified general
bare-PV transport of that intrinsic compiler.

## 3. An alternative sufficient premise on ordinary SAT runtime

At i=1 one can state a direct ordinary algorithm hypothesis:
there exist fixed h,c such that SAT has deterministic worst-case
runtime at most

    E_(h+1)((L_(h+1)(N))^c)

at physical input length N. For h=0 this is quasipolynomial
SAT; h=1 is time 2^(2^((log log N)^c)), and higher fixed h
gives larger subexponential functions. Under this external
upper bound, an EXP^NP computation on input m uses oracle
queries of length N≤2^poly(m) and exponentially many queries.
Substitute the fixed ordinary SAT algorithm. L_(h+1)(N)
≤L_h(poly(m)) ≤ (L_h(m))^C eventually. Thus total deterministic
simulation is in R_h, and the theorem applies. This is a
sufficient premise, not asserted equivalent to the compact
class upper bound. It permits ordinary P≠NP in the statement
without forcing P=NP by definition.

Contrapositive: a proof of the original ¬D in T₂¹ (or PV₁)
would rule out *all* those fixed-log-height ultra-subexponential
SAT time bounds, without separately assuming P≠NP. This is a
precisely scoped conventional-complexity consequence of a
hypothetical proof, not a proof that those lower bounds hold.
It does not establish ETH, and no claim about the known status
of ETH is necessary. Merely assuming SAT has time
2^(N^o(1)) or that ETH fails does not ensure our finite-stage
rate closure: e.g. the numerical bound
2^(2^(sqrt(log N))) has exponent subpolynomial in N; after
one application to N=d, taking log twice through the next
application yields log-work 2^(2^(0.5 sqrt(log d))),
which eventually exceeds d. This is a barrier to the simple
cost propagation, not a general impossibility.

## 4. Scope and literature
C3422 already gave the logical transfer from the exact class
equality; C3406/C3414 use different parallel search assumptions.
This cycle's mathematical advance is the explicit finite-depth,
fixed-height log-conjugated rate weakening and consequent
time-scale lower-bound requirement for any proof of ordinary
¬D. Related ultralow-rate upper bounds and time hierarchy
are classical; we do not assert peer-validated novelty.
No new empirical claim about consensus. The results remain
conditional, and the user's priority of credible minimal
hardness-only hypotheses is unresolved. No paused BRCP,
PaidEscape, or unary-hull route revived, no public push.
