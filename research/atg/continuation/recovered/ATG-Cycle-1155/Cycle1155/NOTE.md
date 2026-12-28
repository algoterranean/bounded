# ATG Cycle 1155 — a descending EF-hardness adversary for certified KPT games
2026-12-27. Focus: conventional P=NP independence from ordinary PV1 under the complementary standard truth assumption. This is a candidate mathematical conditional theorem, not a resolution of P vs NP or independence from bare P=NP. The PV1-to-local-circuit implication for the exact native variable-code D uses C1139's bounded-witness argument, with its existing source/native-calculus audit caveat.

## Result

Let FDP(EF) mean the ordinary *binary*, nonconstructive feasible disjunction property: there is a fixed polynomial p such that if A(x) and B(y) have disjoint variables and EF has a proof of A∨B of size s, EF has a proof of A or B of size at most p(s) (include formula sizes in s if necessary). This is often called weak FDP, distinguishing it from algorithmic FDP and the strong arbitrary-arity FDP. Assume EF is not polynomially bounded and has this binary property.

Then PV1 cannot prove the usual polynomial-size SAT search-circuit upper bound
  ∀n ∃C of size poly(n) ∀ legal F of length≤n, ∀w,
       V(F,w) ⇒ V(F,C(F)).
In fact no constant-round, polynomial-message SAT-search student strategy can have polynomial-size EF proofs of its full KPT success disjunction. With the C1139 bridge D-provability⇒PV1-provable local SAT search circuits, this yields PV1 ⊬ D. In particular:
  standard P=NP + EF not polynomially bounded + binary FDP(EF)
  ⇒ D (the conventional P=NP sentence) is independent of ordinary PV1.
The second nonproof in this truth scenario is by standard soundness. The statement also gives a proof-complexity dichotomy independent of P=NP: if PV1 proves the local SAT circuit bound and EF is not p-bounded, then EF fails binary FDP.

The exact word "binary" matters; no strong arbitrary-arity FDP is assumed. Neither EF lower bounds nor binary FDP are known in general. No claim either follows from P=NP or is guaranteed simultaneously with it.

## 1. Proof-length spectrum by restrictions

Write s(G) for minimum EF proof size of ¬G for an actually unsatisfiable propositional formula G (EF refutation). Include formula size in the measure. EF has the elementary uniform polynomial transformations: restriction, substitution by circuits via extension definitions, composition, concrete circuit evaluation, and splitting on a variable: from proofs of ¬G|x=0 and ¬G|x=1 obtain proof of ¬G of size ≤(n+s0+s1+2)^b for a fixed b, where n bounds |G|. For a CNF, restrictions remain CNFs; simplify constants with feasible Frege proofs. All these transformations are standard syntactic operations, not assumptions about proof complexity. If hard formulas are initially arbitrary tautologies, negate and use Tseitin CNF with explicit extension definitions. A short EF refutation of the resulting CNF yields a polynomially related EF proof of the original tautology by substituting definitional gate values, so EF non-p-bounded ⇒ superpolynomially refutation-hard CNFs.

Choose an increasing sequence of size bounds n and unsatisfiable CNFs G_n of encoded length ≤n such that S_n=s(G_n) grows faster than every power of n along the sequence. No computable choice is needed. For any threshold T>n^c (eventually, fixed c sufficiently large for fully fixed formulas) with T<S_n, traverse the finite restriction tree of G_n. As long as a child has proof size>T move to one such child. At some node H the node's proof size is >T while both children's are ≤T; leaves have polynomial-size trivial refutations. Then
   T < s(H) ≤ (n+2T+2)^b ≤ T^B
for a fixed B and sufficiently large T (e.g. B=2b+2). H has length ≤poly(n), with any encoding overhead absorbed into the capacity bound. This obtains intermediate proof hardness at any *multiplicative exponent* between n^O(1) and S_n, without assuming hard families dense by length. All H actually unsatisfiable. It is vital to use restrictions; arbitrary padding alone would not guarantee this spectrum.

## 2. The exact certified finite-round game

Assume towards a contradiction that the indicated circuit upper bound for SAT search has a PV1 proof. KPT gives a fixed r and fixed FP terms C_i(n,z_<i) where z_j=(F_j,w_j), and PV1 proves their success disjunction. Cook translation gives EF proofs of polynomial size in n of
   ∨_{i=1}^r [ V(F_i,w_i) ⇒ V(F_i,C_i(n,z_<i)(F_i)) ]
with actual circuit-evaluation extension definitions. The function C_i is a circuit description, and the combined computation/evaluation on F_i is polynomial size in n for fixed r. Malformed candidate circuits can be normalized to a legal default circuit, by an explicit PV computation; equivalently include their shape tests in the certified property. All formulas/witnesses in a fixed padded capacity n (replace n by a polynomial if raw encoding or Tseitin overhead requires). Substitute specific legal constant CNF codes F_i but leave w_i free, with pairwise disjoint witness-variable blocks. Standard instantiation of the universal propositional translation and its extension definitions costs polynomial. One may use circuits via gate-variable constraints: V(F_i,w_i) can be the ordinary conjunction of literals/clauses on padded assignment bits w_i, with harmless padding, whereas the failure of student evaluation has fresh extension gate variables and uses only earlier challenge witnesses. All earlier histories include constant F_j and their w_j.

Let
   A_i(w_i) := V(F_i,w_i),
   N_i(old variables,e_i) := Ext_i ∧ ¬V(F_i,C_i(n,z_<i)(F_i)),
   H_i := H_{i-1} ∧ N_i ∧ A_i,
with H_0 true. Ext_i is the acyclic defining constraints on fresh gate variables e_i computing the student's candidate and answer. Any gate variables used in evaluating A_i itself can instead be placed inside its fresh block, or use the literal CNF directly. No current witness w_i appears in N_i. H_i is actually unsatisfiable, because each F_i chosen actually unsatisfiable. The assumed EF proof of the KPT disjunction, instantiated with all these constant F_i, gives a polynomial EF refutation of H_r: collect the extension definitions and negate the full disjunction. This is the precise contradiction we target.

## 3. Preserve superpolynomial hardness round by round

First round F_1=G_n. The candidate evaluation depends on n only (and the constant F_1), so has a fixed actual assignment output which must fail the unsatisfiable F_1. There is a polynomial EF proof of that concrete computation/failure with its extension definitions; by evaluating or discharging the fresh gate variables, any short EF refutation of H_1 yields a polynomially related refutation of F_1. Hence s(H_1) ≥ S_n^{a_1} for a fixed a_1>0 and sufficiently large n along the hard sequence. No uniform ability to find a proof of G_n is assumed; only evaluation of a fixed student's polynomial-size circuit on constant F_1.

Inductive step: assume s(H_{i-1})>S_n^a with fixed a>0. Choose F_i as a restriction of G_n with
   S_n^β < s(F_i) ≤ S_n^{Bβ},
where β=a/(16CB) for a sufficiently large fixed C bounding all proof transformations in this finite game (and B≥1 from §1). This is possible for large n because all S_n^β≫n^k and β<1. In particular the new hard formula is substantially easier to refute than previous H_{i-1}, yet still superpolynomially hard.

Put J_i=H_{i-1}∧N_i. Suppose J_i had an EF refutation of size s≤S_n^{a/(4C)}. This proof yields
   H_{i-1}∧Ext_i ⇒ V(F_i, candidate output).
Independently, a shortest EF refutation of the actually unsatisfiable F_i can be instantiated on the candidate's output gates (and all appropriate assignment-encoding bits) to prove ¬V(F_i, candidate output) under the extension definitions. Compose and discharge the fresh deterministic gate definitions: get EF refutation of H_{i-1} of size at most
   (n^K+s+s(F_i)+2)^C
for fixed K,C (or enlarge C to absorb fixed exponents/constant overhead). Since s(F_i)≤S_n^{a/(16C)}, both terms are small compared to S_n^{a/C}, and for large n the displayed bound is <S_n^a. Contradiction. Thus
   s(J_i)>S_n^{a/(4C)}.
This argument proves hardness of the *particular candidate-failure constraint*, even though it is an actual true tautology and may have no short stand-alone EF proof. It replaces the unjustified assumption that all true evaluation claims on variable histories have easy proofs.

Now J_i and A_i have disjoint variables (current challenge witness block fresh; all candidate computations depend on previous history only). An EF proof of ¬H_i = ¬J_i∨¬A_i of size q would, by binary FDP, give a proof of one disjunct of size at most (q+poly(n))^d for a fixed d. But A_i is F_i itself modulo the native verifier translation, with feasible reductions in both directions (pad/restrict constants, discharge deterministic evaluation gates). Thus s(A_i)≥S_n^{β/C'} for a fixed C' if using nonliteral translation; absorb C' into the fixed constants or choose literal CNF A_i. Both J_i and A_i remain superpolynomial in n. Taking a_i sufficiently small, say β/(4d) in the literal convention (otherwise divide additionally by C'), excludes q≤S_n^{a_i}. Hence H_i remains hard.

There are only r fixed rounds, so a_r>0 remains constant. Since S_n grows faster than n^k for every k, S_n^{a_r} also does. But §2 supplied an EF refutation of H_r of size n^O(1). Contradiction.

The use of decreasing proof-length scales is essential: simply using repetitions of one hard tautology would allow a later candidate to copy its earlier fake witness. The implication H→new witness could then have an easy proof even when H is hard. By choosing the new formula much easier (but still hard), an easy proof of that implication would transfer its refutation back to H and violate the hardness invariant.

## 4. Parallel certified games

Same argument if each of a constant number of rounds has polynomially many candidate circuits, all depending only on earlier rounds. In round i fix every challenge formula to the same new hard F_i and identify all current witness blocks with one fresh w_i (valid simultaneous substitution). N_i is the conjunction of failures of all the current candidates with their definitional gates. A short refutation of H∧N_i implies a disjunction of their successes under H and gate definitions; substitute the refutation of F_i into each candidate output, and combine polynomially many implications. The overhead remains polynomial in n,s,s(F_i), so §3 works. No claim that semantic student-teacher witnessing alone provides such EF-certified disjunctions for stronger theories. Ježil–Tsintsilidas (Feb. 2026) Theorems 1.6–1.8 and 4.11 distinguish semantic finite rounds and parallelism; extending the certified proof to PV1+BB is a separate issue.

## 5. Sources and constraints
- Cook–Krajíček, Consequences of the provability of NP⊆P/poly (2007), §3 KPT disjunction (6), §6 propositional translations and Theorem 6.8 on EF/O(1) polynomial boundedness: https://www2.karlin.mff.cuni.cz/~krajicek/steve.pdf . Their result does not by itself say EF is p-bounded. The present argument adds binary FDP and derives ordinary EF polynomial boundedness contrapositively via a finite decreasing-hardness adversary. Novelty is provisional pending wider literature review.
- Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://arxiv.org/abs/2602.19934 ; their semantic separation hypotheses NP not⊆P/poly do not apply under P=NP. Their general KPT theorem supports the fixed-round structure used here.
- Krajíček, On the existence of strong proof complexity generators (2023/2024), https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/on-the-existence-of-strong-proof-complexity-generators/84EA24D938C0775C59BE4D54E5E645B5 . Binary FDP for EF is open; strong arbitrary-arity FDP is not needed. Krajíček, Failure of the strong feasible disjunction property (2026), https://arxiv.org/abs/2604.04830, concerns strong FDP under different hardness hypotheses, not a disproof of our binary premise.
- Garlík, Failure of Feasible Disjunction Property for k-DNF Resolution and NP-Hardness of Automating It, CCC 2024 https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2024.33 . Helps distinguish proof-size FDP from automatability and semantic interpolation. P=NP makes EF proof search automatizable but alone supplies no short proof of a true disjunct.
- C1139 native local circuit interface remains a separate obligation. The unprovability of the textbook local circuit upper bound is explicitly the new mathematical target; the literal D corollary relies on that earlier bridge.

Lean: five supporting formal declarations, including finite restriction threshold crossing and abstract pullback/FDP join invariants. No sorryAx. Python finite controls test threshold crossing and quantitative exponent budget; not formal proof of EF syntactic closure, FDP, or the independence theorem. Next: independently stress-test the proof-length ladder, seek removal of FDP or a stronger natural substitute, and examine whether a model using disjoint witness blocks can supply EF-certified parallelism/stronger T. User requested creativity and ongoing work.
