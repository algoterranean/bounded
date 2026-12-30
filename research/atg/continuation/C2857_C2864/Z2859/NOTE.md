# Z2859 — hard tautology generators and quasipolynomial-length cut

Primary Goldberg–Juvekar–Kabanets, Non-Levin NP-Hardness of Implicit
MCSP and PAC Learning under Few Assumptions, ECCC TR26-091 June4 2026,
https://eccc.weizmann.ac.il/report/2026/091/download/ §2.2 Def7–9,
Thm10–11. Their simulation is NONUNIFORM proof-size simulation, not
FP translation (p-simulation in common terminology). i.o. simulation
means infinitely many formula lengths n, all tautologies x of that
length have a short proof relative to Q. Polynomial: ∃fixed c; subexp:
∀fixed c bound 2^(proof-size_Q^(1/c)), with the i.o. lengths permitted
dependence on c and Q. Relative optima must simulate every other
standard complete CR system. Nonexistence of polynomial optimum
already implies NP≠coNP and NE≠coNE, NEE≠coNEE (GJK cite KP89/KMT03);
nonexistence of i.o. subexp optimum is still stronger, not a theorem
or weak mainstream premise.

Thm10 (KP89) yields for each P a P-uniform generator of size-n
unsatisfiable formulas with i.o. superpoly hardness (∀c i.o.) or
i.o. exp(n^δ) hardness for some fixed δ>0, respectively.
Thm11 (KP89/Ila25) strengthens to a.e.: under no i.o. subexp optimal
PPS, for every fixed PPS P there is a deterministic polynomial-time
unary generator G and δ>0 with min proof size ≥2^(n^δ) at ALL large n.
Generator depends on candidate P, no uniform algorithm extracting G
from its verifier is asserted. Their randomized half-Levin reductions
also use subexp iO; they explicitly lack efficient reverse witness
extraction and their existence proof is nonconstructive in P.
No later inaccessible paper asserted.

## Consequence: ordinary proof-domain independence in stronger language

Fix native raw sound complete CR checker P (restricted to legal CNFs).
GJK Thm11 applies after ordinary polynomial encoding translation:
a P-certificate of actual raw unsat Tseitin conversion of original
tautology ψ is a proof in a standard complete CR system L: include
the original ψ and P payload, verify exact polynomial conversion
and acceptance, output ψ, default a fixed tautology on malformed proof.
L is PPT, sound, complete. Its a.e. exponential hard generators from
Thm11 transfer to native F_m = actual conversion(ψ_m), length poly(m)
after unary finite naming, not length exactly m, and any native P
proof length ≥2^(m^δ') for some δ'>0 eventually (encoding overhead
polynomial; subtract polynomial |ψ| and reduce δ if necessary).
This step is ordinary standard Cook–Tseitin reduction, external to
Lean; no new uniform P extraction or reverse NP witness extractor.
Generator G fixed unary polynomial time, family ambient UNSAT.

HardFamily2859 checks literal native Q=familyChecker(P,G):
false::p accepts P proof; true::1^m accepts exactly F=G(m).
Always complete via P, sound if G ambient unsat, actual named proof
length m+1. Verify legal raw F separately for CR ordinary coding.
Hence Q polynomially short on G; no P proof shorter than stipulated
exponential threshold. All ordinary proofs counted, not algorithm
to find them. No optimal-system hypothesis or cryptography assumed
in Lean kernel; external GJK supplies G and δ'.

In an ultrapower of standard word model over nonprincipal U,
take full initial length cut K of represented words with
(log2(|z_m|+2)+2)^k≤m U-large for every standard natural k.
This contains G(m) and true::1^m (their log lengths O(log m)).
HeightWord is exact Lean code. Kernel QPCut2859 proves downward
closure and closure under any fixed map with logarithmic length
output ≤ max(input heights)^d. For all actual quasipolynomial-time
functions on finitely many words, output log-size has this form
(up to constants absorbed in d because height≥2). Thus K is closed
under ALL quasipolynomial-time function symbols, not merely FP.
Initiality follows from height monotonic in word length (for canonical
natural codes, smaller number→no larger bit size). Every true
universal closure of bounded formulas in expanded language L_QP holds
in K: bounded term values stay inside K, all numbers beneath such
bounds included, atomic relations restrict exactly. Ordinary model
truth via Łoś in ambient ultrapower. This is an external first-order
model bridge using checked downward and closure kernel, not a Lean
formalization of all syntax. Expanded language includes LPV, no
claim it is strictly stronger over original language in proof strength.

For fixed k>1/δ' and a(m)=floor(m^δ'), any actual native P certificate
length≥2^a(m) has height≥a(m), hence height^k>m eventually. NativeQPCut
checks exact implication and simultaneous Q named proof present and
all P proofs absent. Since G ambient UNSAT, it remains internal UNSAT.
The ordinary completeness sentence Comp_P = every legal unsat CNF has
a P proof, and ordinary transfer ∀F,z(Q(F,z)→∃w P(F,w)), are both
standard true yet false in K, hence independent of the true
universal-bounded theory in L_QP, and its sound subtheories including
the ordinary compatible bounded-arithmetic ones. This is stronger
model regime than previous LPV polynomial-length cut but conditional
on much stronger hypothesis; no novelty claim for GJK generators
or previously established LPV transfer independence. Finite families
P_i can be joined with fixed prefix tags; hard generator for their join
omits every P_i in the same K. Compactness of original expanded
language plus a named F then yields some model omitting all standard
CR certifiers simultaneously; do NOT infer one fixed P-uniform G
hard for all CR systems, impossible since Q=familyChecker(G) is short.

Further external strengthening: replace QP height criterion by union
of cofinal length scales C_j(m)=Exp_j(poly(Log_j m)) for fixed j≥1
(as ROOT2855). Every fixed iterated quasipoly growth bound belongs to
some C_j, they nest (increase j and exponent) and closed under fixed
finite composition/constant overhead, each 2^{o(m^ε)} for each fixed
ε>0 by iterated-log comparison. Full cut admits all those explicit
growth symbols yet excludes exp(m^δ') hard certificates. This is
an external extension, not separately checked in this cycle.

## Falsifiable properties and direct D boundary

GJK §2.2 following Thm11: assume SAT(F) implies a coNTIME-subexp
property R(F) (i.e. no efficient checkable countercertificate).
A false-property witness plus full nondeterministic accepting
transcript becomes an ordinary proof of UNSAT(F), so append that
checker as a second branch of any complete P. HardFamily2859 checks
this literal propertyChecker sound, complete, exact +1 bit exclusion:
a.e. hardness for this augmented P implies no cheap actual
countercert on generator. This is the GJK enhancement mechanism,
not proof of arbitrary universal properties. A property can only be
enhanced after actual SAT⇒property implication; finite hard
generators do not supply missing SAT witnesses. The favorable
ordinary D/KPT event is existence of a true physical terminal
trajectory, typically existential, not coNP. Absence of trajectory
is not cheaply witnessable; half-Levin reduction also lacks the
reverse witness recovery that native Q needs. Thus no direct bridge
to conventional ¬D unprovability, no backwards use of no-optimal
hypothesis. Under this hypothesis P≠NP follows already, so ordinary
positive nonproof via soundness is unsurprising. EF is one fixed P;
a.e. exponential standard EF hardness follows but is not PV-proof
of such hardness or unprovability of fixed-poly lower bound (Oliveira
5.14). GJK+strong iO Theorem46 high circuit hardness, not reverse
unprovability theorem for Oliveira 5.8. Primary survey
https://arxiv.org/pdf/2504.04416 exact scope retained from Z2843.

## Seal
16 fresh Lean prints: HardFamily2859 (7, 2 free), QPCut2859 (5),
NativeQPCut2859 (4). No sorryAx, all clean standard axioms. Replay
in that order, actual archived PaperII and pinned Mathlib. No
commit/push. Conditional model consequence is external asymptotic
and model transfer, with concrete native proof and cut kernels checked.
