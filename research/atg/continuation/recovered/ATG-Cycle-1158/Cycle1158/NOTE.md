# ATG Cycle 1158 — quantitative disjunction-profile theorem
2026-12-27. Target ordinary PV1 conditional independence in standard P=NP branch. C1155's finite-round hardness argument has a stronger quantitative form. This isolates the genuine remaining gap in C1157; no bare P=NP independence proved.

## 1. Two finite proof complexity profiles

For any sound ordinary propositional proof calculus P p-simulating EF/CF and feasibly closed under circuit substitutions, restrictions, extension definitions and composition, let ell_P(A) be minimum total proof size of tautology A (including conclusion), infinity if not tautology. Put:
  H_P(n) = max {ell_P(A): A tautology, |A|≤n},
  Delta_P(s) = max { min(ell_P(A),ell_P(B)): A,B disjoint input variables, some P-proof of A∨B of size ≤s}.
Take the max with s and 2 to avoid emptiness and monotonicity issues. For the second max at least one disjunct is true, so value finite on every finite s. Both profiles are nondecreasing. Standard FDP is exactly a polynomial upper bound on Delta_P. This concerns proof *length*, not finding a true disjunct.
A variant using maximum refutation sizes for legal CNFs is polynomially equivalent for comparisons to fixed iterates: Tseitin encode negated tautologies, and use feasible CF/EF substitutions to transfer refutations back. Define H using the CNF convention in the proof below, or absorb polynomial changes of input and output lengths.

## 2. Quantitative theorem (candidate proof, paper-level)
Assume a constant r-round, polynomial-size **P-certified** KPT success disjunction for uniform polynomial-size SAT search circuits. In particular, a PV1 proof of the usual uniform poly SAT search-circuit upper bound gives such a disjunction in EF and hence P, by KPT and Cook translation. For each fixed r and the strategy/proof conventions, there are fixed integers c,C,K such that, putting
  F(x) = (x + Delta_P((x+2)^c) + 2)^C,
one has for all sufficiently large n
  H_P(n) ≤ F^r(n^K)
up to fixed polynomial encoding conversions (absorb into K,C). Here F^r is r-fold composition, not an exponent.

Proof: choose an actual hard unsatisfiable CNF G of size ≤n with refutation size S>F^r(n^K). All syntax and circuit widths in the fixed KPT game at capacity n (or polynomially adjusted capacity) cost n^O(1); take K sufficiently large. Set T_r=n^K and T_{i-1}=F(T_i), for i=r,...,2. By the restriction-spectrum lemma in C1155, for each i≥2 choose actual unsat F_i, restriction of G, with
    d_i < ell_P(¬F_i) ≤ (n+2d_i+2)^b,
where d_i=Delta_P((T_i+2)^c) and b is the fixed CF-style split proof overhead. S>F^r(T_r) ensures the root hard enough for each intermediate threshold, and d_i≥n^K ensures leaf proof bounds satisfied. Take F_1=G.

Use the same H_i as C1155: conjunction of all prior fresh fake-positive witnesses A_j=V(F_j,w_j) and candidate-failure constraints N_j (which use only earlier witness blocks and fresh deterministic gate definitions). J_i=H_{i-1}∧N_i; A_i uses independent current block. The assumed KPT proof refutes H_r in size ≤T_r after substituting the actual F_i constants.

Backward elimination is now purely quantitative. If H_i has a proof of refutation size ≤T_i, then a proof of ¬J_i∨¬A_i of size ≤(T_i+2)^c exists. The definition of Delta_P supplies a proof of one disjunct size ≤d_i. By choosing F_i with refutation length >d_i, the A_i option is excluded (if verifier translation differs add a fixed polynomial margin; use literal CNF with harmless assignment padding as in C1155). Thus J_i has refutation ≤d_i. Combining this with the shortest P refutation of F_i substituted at the student's output, discharging deterministic gate definitions, refutes H_{i-1}. The bound is a fixed polynomial in n^K, d_i and (n+2d_i+2)^b, hence ≤F(T_i) with C chosen large enough. The first round candidate is ground, its failure has a short evaluation proof, so refutation of H_1 of length ≤T_1 yields refutation of G of length ≤F(T_1). This contradicts S>F^r(T_r). No FDP assumption or proof of the actual lower bounds inside T2 is used; the theorem is a necessary growth relation between two standard proof complexity functions. The prior ladder is its polynomial-Delta special case.
Polynomial parallel proposals per fixed adaptive round still work for **certified** games: use one fresh common witness, conjunct all polynomially many candidate failure constraints, substitute refutation F_i into each candidate output. Constants increase, not the number of iterates. No assertion about semantic-only student-teacher witnesses in stronger T.

Consequently, assuming standard P=NP and the C1139 bridge, if for every fixed c,C,K,r there are arbitrarily large n with H_EF(n)>F^r(n^K), then literal conventional D is independent of ordinary PV1. The quantifier order is crucial: the fixed bounds would be determined by a hypothetical proof. No claim this condition follows from bare EF nonp-boundedness.

## 3. New rate-based conditional examples

(1) EF not quasipolynomially bounded (its hardest tautologies exceed exp(log(n)^k) for every fixed k along a sequence) together with quasipolynomial Delta_EF (a fixed exponent) suffices for the P=NP conditional independence. Finite compositions of quasipolynomial functions remain quasipolynomial.

(2) EF exponential-type proof lower bounds exp(n^epsilon) infinitely often, for some fixed ε>0, together with a much weaker-than-quasipolynomial disjunction upper bound, e.g.
    Delta_EF(s) ≤ exp(exp((log log(s+c0))^d))
for some fixed d≥1 and appropriate c0, also suffice. Indeed for sufficiently large x, log log F(x) ≤ (log log x + O(1))^{d'} for a fixed d' (polynomial substitutions/outputs only alter constants). After any fixed r iterations on n^K, log log F^r(n^K) ≤ (log log n)^{O(1)}, hence log F^r(n^K) = exp((log log n)^{O(1)}) = n^{o(1)} and proof bound is exp(n^{o(1)}). This contradicts exp(n^ε) lower bounds. Both assumptions are open for EF and not asserted consequences of P=NP. This gives a quantitatively weaker disjunction premise than any fixed quasipolynomial bound at the price of stronger ordinary proof lower bounds; it is not simply another fixed-degree guard.

(3) Any iteratively subexponential disjunction profile works with sufficiently strong exponential-type proof lower bounds. The precise profile theorem is more general than these examples.

## 4. Constructive profile threshold queries in the P=NP scenario

Under actual P=NP, for an ordinary fixed polynomial-time P-verifier, the tests H_P(n)>t and Delta_P(s)>t (unary bounds) are deterministic polynomial time in n+t or s+t, respectively. For H: guess formula of size≤n, check standard tautology using P=NP, check no P proof of length≤t by a polynomial-time decision of the NP proof-existence problem. Then decide the outer existential using P=NP (and recover a witnessing formula if positive using standard search-to-decision). For Delta: guess bounded P proof of A∨B, check disjointness, and check both disjuncts lack bounded P proofs; soundness ensures at least one taut. All checks are polynomial in unary s+t and NP outer existential collapses. Doubling t and binary search computes exact profiles in time polynomial in the index plus output *value*, not its bit length. This is a concrete diagnostic for the new relation, not a proof of any asymptotic inequality or a PV1 proof that the selected SAT algorithm is correct.

## 5. Check against C1157 self-guard

C1157 gives Q with Delta_Q(s)≤poly(t(s)) and H_Q(n) superpolynomial from ordinary EF hardness, where t(s)=s^{a(s)} is arbitrarily slowly unbounded. The quantitative theorem shows exactly why this is insufficient: H_Q must outrun *finite iterates* F^r(n^K), not merely every power. The crude simulation by proving each selected lemma exhaustively gives a hardness transfer on scale roughly t(O(log H_CF(n))) with fixed powers (assuming explicit circuit input size counted), but log H_CF(n)≤poly(n) by exhaustive proof, so that lower estimate cannot generically exceed the first, let alone rth, t iterate on n^K. This is a limitation of this particular lower-bound estimate, not an impossibility theorem for all self-guarded systems or a claim H_Q actually small.

Avoid more variations of the same quantitative guard until a new proof-length transfer is identified. An alternative line from contemporary literature: Khaniki–Pich, Efficient Adversaries (CCC 2026), https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.8/LIPIcs.CCC.2026.8.html introduces proof-certified adversaries and antichecker conditions, relevant to P≠NP and fixed-clock refuters. Their canonical-pair hardness hypothesis is incompatible with P=NP and should not be imported into that branch. Investigate next whether an adversary for the exact *native fixed-time SAT lower-bound statement* can be constructed or characterized from natural proof complexity hypotheses, connecting to C1130/C1135; distinguish proof-size, semantic refuter and actual trace/circuit interface. Another relevant source: Pudlak's *On the complexity of finding proofs of lower bounds* https://iuuk.mff.cuni.cz/~koucky/EPAC/papers/TechRep-Pudlak-ArXiv-2007.14835.pdf on local reflection/hardness, and Lu–Santhanam–Tzameret ITCS 2026 https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.99/LIPIcs.ITCS.2026.99.html for iterated lower-bound formulas in weak algebraic systems. Avoid confusing unknown validity of those formulas with established hard tautologies.

Source base: Cook–Krajicek (2007) https://www2.karlin.mff.cuni.cz/~krajicek/steve.pdf ; Krajicek 2026 strong FDP failure https://arxiv.org/abs/2604.04830 . C1155 and C1139 archives for the central proof. Wider novelty review still required.

Five supporting Lean declarations: monotonic iterate, growth, backward budget, threshold disjunct exclusion, threshold witness. Python finite toy profiles, recurrence budgets and logarithmic growth envelopes. These are formal/computational components, not proof of the full EF proof-complexity theorem, asymptotic bounds, or exact native bridge. No repository updates.
