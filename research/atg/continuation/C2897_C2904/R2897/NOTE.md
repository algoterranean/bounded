# R2897 — APX₁ KPT oracle uniformization, actual replay costs, public-sample obstruction

No BRCP, paid markers, unary hull or modified D. New exact
meta-theoretic transfer under standard derandomization, plus
a restricted negative-D source extension and a concrete reason
why the unqualified nonuniform-circuit result is insufficient.

## 1. Primary result precisely

Chen–Li–Oliveira–Williams, *A Theory for Probabilistic
Polynomial-Time Reasoning*, [arXiv:2602.09302v2, Dec26 2026]
(https://arxiv.org/html/2602.09302v2), §2 Definition2.3,
Theorem2.5, Proposition2.8, §5 Definition5.11/Theorem5.12,
Theorem5.21 and proof in §5.6. Use v2 (authors acknowledge
correction elsewhere to random restriction lemmas).
APX₁ admits universal axiomatization in extended
PV(P) language. P(C,Δ) must output a rational encoding
in [0,1] approximating acceptance probability by additive
1/|Δ|, with actual length bound |C||Δ|² and exact value on
SYNTACTICALLY constant circuits. Any valid total oracle of
that kind gives a standard/admissible model. Not required
to equal exact probabilities or to recognize semantically
constant circuits. There are no nested oracle gates inside
C, although terms may use sequential/adaptive P calls.

Theorem5.12: for PV-language quantifier-free ϕ, proof
∀x∃y∀z ϕ in APX₁ yields fixed finitely many actual
PV(P)-term KPT students whose disjunction holds in
all standard approximate-oracle models. Choose a nonuniform
polynomial-size CAPP circuit family to obtain deterministic
circuit students in standard model. This is not an
efficiently uniform choice of those circuits. Specifically
the student's literal input contains original solver code e
and unary degree d, plus actual prior response packets.
Hardwiring the nonuniform student circuits for length L
inside e may enlarge |e| beyond L; no fixed-point theorem
for arbitrary polynomial advice size, nor general effective
compiler. Likewise prior native responses may have greatly
varying lengths which must be paid. Theorem5.12 alone does
not meet R2817's uniform finite program requirement.

## 2. Exact CAPP oracle from promise derandomization

Suppose promise-BPP=promise-P, the standard plausible
derandomization assumption in its PROMISE form (do not
silently replace by ordinary BPP=P). Then CAPP has a
total ordinary deterministic polynomial-time implementation
satisfying APX's standard-oracle specification.

For actual circuit C with acceptance probability p and
positive unary precision k=|Δ| choose grid j/(2k).
A promise-BPP threshold comparator has, on j and k,
obligations output high when p≥j/(2k)+1/(4k), low when
p≤j/(2k)−1/(4k); on the intermediate interval either
output allowed. Polynomial random sampling in |C|+k
gives this gap comparator. By assumed promise-P it has
one total deterministic polynomial-time realizer with the
same promise obligations. Evaluate grid thresholds j=1..2k
and set j=0's answer high manually. Output q=j*/(2k)
for LARGEST high j*. No comparator monotonicity needed.
If j*>0, high implies q < p+1/(4k) (weak ≤ sufficient).
If j*<2k, next j*+1 low implies
p ≤ q+1/(2k)+1/(4k)=q+3/(4k).
At endpoints use 0≤p≤1. Thus |q−p|≤3/(4k)≤1/k,
independently of arbitrary gap answers. Output rational
has O(log(k+2)) bits; handle syntactic constant
circuits by direct deterministic gate evaluation as APX
requires, and malformed or precision-zero cases by
their designated encoding/default convention. For any
finitely many small encoding/length exceptions, precompute
the exact admissible output. The binary rational encoding
is within the prescribed polynomial length cap for all
remaining inputs; no binary precision exponent.
Under weaker promise-BPP⊆promise-QP the same construction
gives total quasi-polynomial deterministic CAPP, preserving
actual polynomial OUTPUT length even while evaluation
time is quasipolynomial.

Let U be all true universal-open LPV sentences, assuming
the common old-language native encoding/definitional PV
signature already fixed by the project. Under promise-BPP
=promise-P interpret every APX function symbol by its true
ordinary FP computation with chosen approximator. Universal
axioms (Proposition2.8) become true universal quantifier-free
PV sentences, thus belong to U. Translation of all
first-order deductions respects function substitution,
and old LPV sentences unchanged. Consequently

    Conseq_LPV(APX₁ + U) = Conseq_LPV(U).

Also Conseq_LPV(APX₁)⊆Conseq_LPV(U).
This exact conditional conservativity statement is for U
(the non-effective true universal theory), NOT for bare
PV₁, since substituted true axioms need not be provable
in PV₁. Any actual old-language U-unprovability or
independence theorem transfers to APX₁+U under this
additional derandomization hypothesis, and nonproof in
bare APX₁ follows too. If one already has independent
old-language D under a premise over U, same conditional
lift works. This does NOT independently establish such
a credible U-independence theorem for ordinary D.
PH noncollapse alone does not imply the needed promise
derandomization as a known theorem.

## 3. Uniform quasi-poly source replay under restricted proof-bearing interface

Even without full promise-P, under promise-BPP⊆promise-QP,
a fixed APX proof's actual extracted PV(P) terms evaluate
by an ordinary uniform quasipolynomial deterministic
algorithm. Fixed nested composition still quasipolynomial
because P output length is polynomial, and total oracle
calls polynomial in actual term input. Evaluate using the
SAME deterministic oracle every time and reconstruct
all actual chronology, not approximate oracles for Q.
The resulting finite-round student wins by standard-model
soundness for old-language ¬D if that proof existed.

Suppose the resulting ACTUAL term source has R2889
first-context sparse PC shared-seed functionality
certificates (or R2881 Resolution) for every essential
repeat case, with compiler and certificate producer
quasipolynomial in actual first-context bytes and charged
metadata. Here seed and other charged summaries together
at most polylog(d), including any costs of representing
known observations. Actual first-context projection relation
must have true coverage; no generic producer assumed.
Hakoniemi interpolation on supplied sparse finite-field
PC certificates provides actual verified witness menus in
2^{polylog(d)} · quasipoly(context) time.

Adapt R2817 unchanged staged first-match native wrapper:
let b≥2 bound log(d+2) plus total summary/seed lengths;
b=polylog(d). For fixed r and all actual compiler, term
and certificate costs choose fixed exponent q so if earlier
actual phase history sizes ≤2^{O(L_{i−1})}, current phase
work ≤2^{C_i (L_{i−1}+b)^q}. This includes all physical
history replay cost, actual proof length and enumerated
candidate verification; original first-match comparison
reads at most generated key size, no whole huge external
input scan. Fix L_0=b and L_i=b^{(q+1)^{i+1}} (or fixed
larger slack constants and exponents). Since each successive
exponent dominates previous^q by a full growing b power,
[L_i] pays actual stage work; same exact finite phase
time is 2L_i+(2L_i+1)2^{L_i}. Earlier first-key simulation
strictly earlier stage; no current-time circularity.
All L_i=polylog(d) since r,q fixed, hence o(d); total native
time <2^d≤(|F|+2)^d for large d. Actual valid Q histories and
verified SAT witnesses follow R2817. Thus SUCH a source
cannot win; extension from ordinary FP students/resources
to uniformly quasipolynomial source and PC compiler.
This is a conditional **restricted proof-source** theorem,
not ordinary D nonproof absent justification for the
structural certificate property. The exact native self-
compiler is inherited external proof, not newly kernel-
checked. Ordinary FP CAPP case can keep R2817's larger
sublinear summary budget; QP case explicitly uses
polylogarithmic bound rather than silently using arbitrary
h=o(d) through polynomial exponents.

## 4. Unconditional randomized online student and public sample barrier

The same APX KPT term source can be run by a uniform
randomized student using fresh estimates with **memoized
actual query keys (C,Δ)**. On j-th NEW oracle query,
conditional on all earlier randomness/teacher data, run
sample estimation with failure ≤ε_j=ε·2^{-j} (polynomial
in unary k and j using repetition; j charged). Round to
short grid with reserved slack; syntactic constants exact.
Repeat SAME key returns exact cached rational even if
alternative estimates would both be correct. Against any
adaptive teacher which sees past data but not future fresh
coins, probability of any bad estimate along one finite
reached run ≤Σ ε_j≤ε. On all-good run the consistent finite
memoized partial function extends to a valid full standard
oracle: use exact or another admissible fallback for
other inputs. Applicability of the APX proof is therefore
to that very consistent full oracle, regardless of
adaptive path, so the selected student must eventually
win. This does not require a globally correct sample bank
across every possible input. No claim about teacher with
advance access to all fresh coins. Time polynomial in
actual reached inputs/packets and log1/ε.

Why cannot simply freeze a finite sample bank inside the
ordinary native self-replay solver code to get that
uniform deterministic student? Here is an exact
counterexample to public-bank global CAPP support:
encode a list B of M n-bit samples using R2849 actual
unreachable rows of a legal immediate-YES native code
E_B (size O(Mn log(Mn+2)) actual dense table). Given e,
a polynomial-time program reads exact sample bits from
those literal dead-state rows and forms a Boolean
membership circuit C_B(x)=[x∈B], OR of all equality
checks (literal paid NAND circuit, no oracle).
Its empirical acceptance on B is 1, but true acceptance
is |set(B)|/2^n≤M/2^n≤1/4 for M≤2^{n-2}, hence error≥3/4,
violates APX validity already at k=4. Exact syntactic
constant requirement irrelevant since C_B tests inputs.
This is an actual permitted program reading original e
and creating an oracle query. If the bank is hardwired
in e after choosing sample seed, query depends on the
same public bank; ordinary fresh randomness union bound
does NOT certify validity against such input-dependent
test. Enlarging polynomial bank does not fix it for
large n. It rules out naive public fixed sampling as
a universally valid oracle implementation, NOT a proof
all minimal APX students contain this query, nor a
barrier to uniform deterministic CAPP derandomization,
nonuniform APX circuit students external to e, or
hardness-based PRGs meeting correct quantifier conditions.
No generic SAT-reflector obstruction asserted.

## Verification

Oracle2897.lean standalone Std: seven clean prints (0 free),
no sorryAx: grid bounds incl endpoint, coherent finite
oracle extension, public membership samples, quarter
error, exact scale step and strict growth. External
probability, APX interpretation, deterministic derandomization,
PC certificate generation and staged machine proof remain
mathematical above. oracle.py exhaustive rational
threshold ambiguity grid for dyadic p: 3805 controls.
Actual historical literal bank code and paid D2626 NAND
membership circuit: 2,298,872 native code bits,
3,014 literal NAND wire bits,112 exact truth-table checks,
3 genuine immediate-YES old Q packet checks. True
acceptance 1/4,1/8,7/64 vs empirical1. No claim this is
the APX native proof calculus itself. No push.
