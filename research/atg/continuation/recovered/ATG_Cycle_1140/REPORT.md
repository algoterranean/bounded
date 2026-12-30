# Cycle 1140: EF bridge audit and a diagonal-output support criterion

Date: 2026-12-27. Continues C1139 (the conventional native terminal SAT
decision sentence D). No repository publication. This is a local research
note, not a replacement manuscript.

## 1. Literature audit: the stronger premise is not verified

Pich and Santhanam's arXiv:2312.08163v1 introduction, p. 2, states a
nonuniform SAT circuit consistency consequence of propositional proof-system
lower bounds, referencing Krajicek, *Proof Complexity* (2019). Their author
copy contains the same sentence. Their alternate ECCC TR23-199 introduction
does not give that consequence. The 2026 JACM article is indexed under
DOI 10.1145/3801091; the publisher full text was not accessible in this
audit. The 2019 book's official publisher chapter access was likewise
limited; no claim to have inspected the complete published text.

Krajicek's own BCTCS 2021 slides, p. 26, give the standard scheme negating
each **fixed polynomial-clocked algorithm's** soundness. His 2025 author
book *Proof Complexity Generators*, Ch. 7, pp. 83–84, states the EF/ER
lower-bound consequence in terms of NP versus coNP consistency with
S^1_2(PV), and expressly discusses the scenario P=NP with no provably
correct solver of a particular kind. Cook–Krajicek 2007, Section 6, distinguishes
the ordinary EF consequence from the nonuniform advice consequence;
Theorem 6.8 concerns EF with advice, not plain EF. Krajicek–Oliveira 2017
distinguishes their unconditional fixed-degree result for some P language
from a fixed SAT circuit statement. Krajicek's errata (17 July 2025) do not
resolve the Pich–Santhanam wording.

Conclusion: the available sources support the named-solver scheme, not
the stronger SAT circuit scheme needed in C1139. Do not cite the stronger
claim as proved. No claim is made that the sentence is definitively a typo,
since the exact 2019 published proof and 2026 journal full text were not
available. Nor is the nonuniform lower-bound consistency inference supplied
by generic EF lower bounds. The broad EF/advice assumption from C1138 has
already been withdrawn.

Sources:
- https://arxiv.org/pdf/2312.08163 (p. 2, then Theorem 1)
- https://users.ox.ac.uk/~coml0742/papers/eopt.pdf
- https://eccc.weizmann.ac.il/report/2023/199/
- https://doi.org/10.1145/3801091 (2026 article; full text not checked)
- https://www.cambridge.org/core/books/proof-complexity/80BDF46F373753B475550D04F58098A3 (2019)
- https://www1.karlin.mff.cuni.cz/~krajicek/talk-prf-bctcs-3-21.pdf (p. 26)
- https://www2.karlin.mff.cuni.cz/~krajicek/k4.pdf (Ch. 7, pp. 83–84)
- https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf (Cor. 3.2, Thm. 3.4, §6)
- https://lmcs.episciences.org/3119/pdf (intro and Theorem 2.1)
- https://www.karlin.mff.cuni.cz/~krajicek/err.pdf (2019 errata)

## 2. A concrete SAT-specific alternative: certified diagonal output support

Assume the C1139 meta-bridge T ⊢ D ⇒ T ⊢ a fixed-exponent SAT circuit
upper bound, with the stated object-calculus audit qualifications, and
take T = bare PV1 in a universal PV language. Cook–Krajicek Corollary 3.2
(KPT) then gives finitely many polynomial-time candidate circuit functions
C_i(n,z_1,...,z_{i-1}), with z_i=(F_i,a_i), and an EF-provable disjunction,
at each length n, of

    Sat(F_i,a_i) ⇒ Sat(F_i,C_i(n,z_<i)(F_i)).

Use standard bounded encodings or the framed native equivalent. Lengths
of all words and circuits are polynomially bounded. The disjunction's EF
proof has size n^O(1) uniformly in n, with the fixed proof of the circuit
upper bound held constant. This is KPT/EF translation, not a claim that
D implies a PV1-provably correct *named* algorithm.

Given tautology A, let F encode not-A (in a standard propositional
encoding; alternatively a polynomial CNF reduction with EF-verifiable
extension assignments). Put all F_i=F and all challenge assignments a_i=y,
with common symbolic y. Let v_i(y) be the assignment returned by the i-th
candidate under this diagonal specialization. EF then has a short proof

    not Sat(F,y) OR Sat(F,v_1(y)) OR ... OR Sat(F,v_r(y)).       (1)

For each i let L_i be a finite list of constant assignments. A certified
cover is an EF proof of

    v_i(y) ∈ L_i, equivalently OR_{b∈L_i} [v_i(y)=b].          (2)

Each b is rejected on F, since A is a tautology, and this fact for a
concrete b has a polynomial-size EF proof by direct evaluation. Using
(2), congruence for the circuit Sat and disjunction elimination obtains
not Sat(F,v_i(y)). Combine with (1) and the ordinary EF evaluation
equivalence for the fixed formula F to obtain A. All operations use
extension definitions and polynomially many local Frege inferences. If
B is the total size of the EF cover proofs, and M=∑_i |L_i|, the total
proof size is bounded by poly(n+B+M); encoding length of each assignment
is poly(n). This is a mathematical proof-size bound, not Lean-verified
object EF.

Consequently, if every tautology A has such covers with B+M polynomial in
its length (for one fixed KPT family from a proof), EF is polynomially
bounded. Contrapositively, if EF is not polynomially bounded, any KPT
family extracted from a hypothetical PV1 proof of D must have tautologies
on which the certified cover cost exceeds every fixed polynomial bound.

More sharply, on an EF-hard sequence, either a diagonal output ranges over
superpolynomially many assignments, OR even its small exact output list
has no uniformly polynomial-size EF membership proofs, in the following
precise joint sense: for every fixed polynomial constraint on the sum of
support sizes and cover proof lengths there are hard instances violating
at least one constraint. This is not an unconditional assertion that the
raw range sizes themselves are large.

Same argument after any fixed *valid counterexample prefix*: specialize
those earlier challenges to concrete witnessed failures and then diagonalize
the remaining challenges. The argument works when a suitable prefix exists
per A with polynomial-size cover proofs for the remaining rounds; no
uniform prefix selector needed for EF polynomial boundedness.

### Geometric reading

One-hot incidence matrix of the diagonal output map v_i is

    M_i[y,b] = 1 if v_i(y)=b, else 0.

Over any field its rank equals the number of distinct reachable outputs:
nonzero columns have pairwise disjoint supports and each is witnessed by
some input row. Each row is a coordinate basis vector, so rank equals
the number of occupied coordinates. Thus the dichotomy is geometric
one-hot support-rank growth OR hard proof of support membership.

A sufficient verifiable low-information architecture is v_i=h_i(g_i(y))
where g_i outputs q_i Boolean bits and the factorization has a short EF
proof (automatic for literal syntactic composition with shared circuit
definitions). Enumerate h_i over all 2^q_i feature values, evaluate
the constant outputs, and prove membership by branching over those bits
in EF. When q_i=O(log n) and certificates have polynomial size, the
cover is polynomial size. No external advice bits need to be trusted.

Do NOT replace the one-hot matrix with the ordinary bit-output
matrix. Identity on k bits has output support 2^k, but a raw bit-output
matrix with only k columns, rank k. Nor does a low semantic one-hot rank
by itself supply a short EF proof of membership. A proof of such a
rank bound has to yield explicit, certifiable support.

### Scope and next obstacle

This gives a necessary condition on any hypothetical bare-PV1 proof
of the exact conventional D if EF is not polynomially bounded. It also
gives a **restricted conditional independence** criterion: if P=NP, EF
is not polynomially bounded, and SAT-upper-bound proofs in PV1 admit the
above certified diagonal support normalization, then D is independent
of PV1 (proof of not-D excluded by standard truth; proof of D excluded
by the cover argument). The normalization is an unproved, SAT-specific
proof transformation, NOT a consequence of P=NP. No evidence it holds
for arbitrary polynomial-time adaptive circuits. Unlike the withdrawn
broad-advice premise, no contradiction with P=NP alone is exhibited;
joint satisfiability is not established. It is not yet a new theorem
of independence under a natural standard computational conjecture.
No claim of publication novelty without further literature review.

The C1139 valid conditional bridge remains available: P=NP plus
consistency of the fixed SAT circuit lower-bound scheme with bare PV1 /
S^1_2 implies independence of D. Standard P=NP + EF LB alone is still
open for this exact formulation. On the P≠NP branch the robust-window
model route is still the strongest route with an external substantive
premise. Do not keep generating variants absent a way to prove one of
the central premises; no next automatic cycle scheduled.

## 3. Reproduction

Lean 4.26.0: `lean DiagonalCover.lean` (7 theorem declarations and one
definition, no sorry; semantic elimination/factor support and one-hot
column facts only). Python 3: `python controls.py` (13,652 finite rank
checks across four fields and eight identity-map regression checks).
No assertion that finite tests or Lean theorem checks formalize the
general EF proof-size theorem or the object-theory C1139 bridge.
