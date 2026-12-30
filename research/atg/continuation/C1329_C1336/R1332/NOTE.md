# R1332 — The hard branch gives an independent cofinal unary witness statement and a tail-omission model

## R1332.1. Future-index generation is incompatible with unary witness immunity

Assume failure of L1265's HALF-GAP-US premise. Thus there is one fixed ordinary FP unary generator g(1^m) of legal marked raw SAT keys, with infinitely many satisfiable outputs and one fixed slow H_half finder that returns valid assignments infinitely often; nevertheless **every** fixed deterministic T_iter finder succeeds on only finitely many positive indices. Here T_iter is the already fixed-level iterated-quasipolynomial union in L1265, not a new bound scheme. Include FP as a subclass. Use actual original raw Val to verify all proposed assignments. Words 1^n below are canonical framed unary indices, with polynomial-time parsing/length.

**Lemma.** Let B be any fixed deterministic T_iter algorithm on input 1^m, outputting a pair (1^n,a), potentially malformed. If n≥m and Val(g(1^n),a) hold at infinitely many m, then there is a fixed deterministic T_iter finder for g succeeding infinitely often, contradiction.

Proof. On input 1^n, enumerate all m≤n. Run this one fixed B(1^m), and if its output has index exactly n and its candidate assignment verifies for g(1^n), output that assignment. Else continue; if none, return failure. Since B is fixed at one elementary tower height, the n repetitions, input scaling, output parsing, and fixed polynomial original Val on explicit outputs fit the same height with enlarged exponent, as in ROOT1287.2. Every successful future-index generator output corresponds to a success of this exact-index finder, and infinitely many m with n≥m give infinitely many distinct unbounded n. Arbitrary g positivity distribution, not just dense successes, is allowed. If B is FP then this scanner is FP. This proves the claimed impossibility for all such B. The slow-finder part of ¬HALF-GAP is not required for this lemma; it will select actual witnessed indices for the model.

## R1332.2. An exact standard-theory provability characterization

Define a natural fixed sentence in the old FP language, using the generator symbol g and exact old verifier:

    INF_g := ∀M ∃N,a [¬Unary(M) OR
                (Unary(N) AND length(N)≥length(M) AND Val(g(N),a))].

All quantifiers displayed are ordinary first-order quantifiers, and the matrix is open LPV by using the FP unary/length/verification characteristic functions. For well-formed unary M this asserts the existence of a positive witnessed g-output at or after its index. Under infinitely many actual positive outputs it is standard true. The malformed guard is included so the matrix holds on arbitrary words.

**Characterization.** For any fixed FP unary generator g with infinitely many satisfiable outputs (not only the hard branch), the following are equivalent:
1. TPV, the true universal FP theory, proves INF_g.
2. There is a deterministic FP total future generator B returning a legal witnessed pair (1^n,a), n≥m, on every sufficiently large unary input 1^m.
3. There is a fixed deterministic FP sound-partial exact-index finder for g, plus an integer C≥1, such that at all sufficiently large m its successful index set meets [m,(m+2)^C].

Proof (1→2): Herbrand witnessing of the ∀∃ open sentence gives a finite list of FP term alternatives; check the open matrix and output the first valid pair. It works at every standard unary input since all universal axioms are true. For (2→3), the FP output-length bound ensures future n≤(m+2)^C; the FP exact-index scanner in R1332.1 succeeds at every n produced by B, hence on every required interval. For (3→2), scan all legal candidate indices in the interval in FP(m), run the finder and verify each result, stop on first valid candidate. For (2→1), finitely many exceptional m can be hardwired with actual witnesses at suitable future indices (infinite positivity), yielding an FP B valid on all unary inputs. Its universal open correctness formula is standard true and thus in TPV; existential introduction gives INF_g. This last implication is not claimed for ordinary PV1, which need not prove a correct algorithm's universal correctness.

This is an exact positive cofinality condition at the level of witness search, not decision, nor requiring all inputs of a SAT length to be easy. Merely infinitely often success of a finder does not imply polynomially cofinal success.

**Consequence under ¬HALF-GAP.** By R1332.1 no FP future generator exists. Thus TPV cannot prove INF_g. Its negation is standard false, hence unprovable by soundness. We obtain independence of this explicitly identified sentence in TPV and in ordinary PV1, from failure of the sufficient recovery condition. It is independence of a unary SAT-witness-supply statement, **not** independence of P=NP or P≠NP. In particular INF_g is not classically equivalent to P≠NP; a simple generator of tautological formulas also satisfies the statement and admits a trivial witness.

## R1332.3. Extension to S^1_2 plus true universal axioms

The same INF_g is independent of the standard definitional LPV extension of S^1_2 augmented by TPV. This covers the stronger base theory S^1_2; no claim of strict inclusion under these assumptions.

Proof. A putative derivation uses finitely many extra true universal axioms ∀z_i A_i(z_i), with each A_i open. By ordinary classical deduction and conversion to prenex form the base S^1_2(PV) proves

    ∀M ∃N,a,z_1,...,z_r [
      R(M,N,a) OR ¬A_1(z_1) OR ... OR ¬A_r(z_r)],

where R is the displayed open matrix of INF_g. Variables irrelevant to the satisfied disjunct can be zero; tuples can be paired by FP coding. The Parikh bound and Buss witnessing theorem for S^1_2 ∀∃ open consequences give a fixed FP function returning such a tuple in N. Every A_i is standard true on every input, so only R can be true. On unary M this FP function produces a future witnessed index. Contradiction to R1332.1. Negation again impossible by standard soundness. This also establishes that TPV and S^1_2(PV)+TPV have the same provability characterization for INF_g in R1332.2: TPV is a subtheory, and the forward direction for the stronger theory now implies item 2 and hence item 1.

Primary witnessing references: Samuel Buss, *Bounded arithmetic and witnessing*, Prague 2009 author lecture notes, especially page 19, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Prague2009/talkslides2.pdf, explicitly states the ∀∃ polynomial-time-relation witnessing consequence for S^1_2 with Parikh bounding. Stephen Cook, *Connecting Complexity Classes, Weak Formal Theories, and Propositional Proof Systems*, author notes, https://www.cs.utoronto.ca/~sacook/slidesPrint.pdf, p.12, records equality of PV and S^1_2(PV) ∀∃ polynomial-time predicate consequences. Our proof with finitely many true universal axioms is explicit above rather than assuming a blanket conservation property without checking this instance.

## R1332.4. Hard-branch genuine tail omission in a model of TPV

Select strictly increasing m_i on which the fixed H_half finder actually returns a valid assignment a_i to g(1^{m_i}) (exists by ¬HALF-GAP). Let A be a nonprincipal ultrapower of the standard word structure, with all fixed deterministic T_iter functions named, and set M=[1^{m_i}] and a*=[a_i]. By Łoś, A has a valid witness a* for g(M). Define K as the substructure generated by M and standard constants under all named fixed T_iter functions. Each element is a value of a fixed finite term in these symbols, hence represented by a sequence obtained by applying a single fixed T_iter algorithm to 1^{m_i} (finite composition and fixed height closure, as in earlier ROOT1287.2; the FP-only hull also works unconditionally). K is a genuine substructure, so its LPV reduct models all true universal FP sentences: universal sentences are preserved by substructures. It contains all standard words and M is a nonstandard unary index.

**Tail-omission theorem.** K has no pair N,a with Unary(N), length(N)≥length(M) and Val(g(N),a).

Proof. If such elements existed, their representations come from two fixed terms in M; join their evaluations into a fixed T_iter B(1^m) outputting the pair. The inequalities, unary legality and verification are open FP facts, absolute between K and A. By Łoś the pair succeeds as a future generator on an ultrafilter-large set of i. Nonprincipal and strictly increasing m_i imply infinitely many distinct m_i. R1332.1 rules this out. Hence no witness for any future g-output is represented in K, not only the chosen anchor g(M). In particular K models ¬INF_g with witness M, while A models INF_g (standard truth by Łoś) and has actual satisfying assignment a* at the anchor. Thus K is a concrete hard-branch model witnessing the nonproof, and the missing witnesses are actual and geometrically/arithmetically present in the ambient extension, not merely malformed raw assignments.

This hull construction is deliberately limited to the future tail n≥m. Other comparability thresholds and larger possible cuts are separate follow-up work. The K model need not satisfy S^1_2; the proof-theoretic extension to S^1_2+TPV above is a separate nonproof argument, not an unjustified induction-closure assertion about this substructure.

## R1332.5. Why the hard branch still does not yield conventional D_FP

The tail-omission model is not itself a model of D_FP. For a fixed represented SAT problem, the internal absence of a witness allows a candidate native solver to return NO and satisfy the candidate-specific NO guard, but this is only one aspect of D_FP. D_FP requires one represented native code/degree to have actual authentic first-terminal record for every represented raw key and candidate, and to return YES with a valid stored witness whenever the key is internally satisfiable. K has all standard words with their actual witnesses and also many unrelated nonstandard formula/witness pairs produced by its fixed functions. Tail omission for g does not provide an algorithm for these other keys, nor a common represented native history bound. SAT completeness of the raw grammar does not say a *fixed unary generator* whose witnesses are missing is search-complete for all K-represented keys.

Similarly the normalized first-upgrade learner from an alleged PV proof of ¬D_FP has arbitrary FP-generated raw formulas, not necessarily an output of g at future index. If one could force any genuine valid late upgrade to give, by fixed T_iter preprocessing of early M, an actual pair (N≥M,a) witnessing g, then R1332.1 would forbid infinitely many such upgrades. The missing step is precisely constructing the actual self-specialized machine/history so that arbitrary proof-extracted keys have this genuine projection and resources. Making a product of a key F and g(M) introduces a different raw problem and does not establish the same-key property for the original proof. Thus the hard branch provides a fresh natural independence theorem and a concrete strong negative anchor, but not a solution for literal conventional P=NP independence. This is the exact next bridge, not a new speculative time assumption.

Status: external mathematical proofs and primary-source verification. No new Lean/native formalization claimed. No remote operations.
