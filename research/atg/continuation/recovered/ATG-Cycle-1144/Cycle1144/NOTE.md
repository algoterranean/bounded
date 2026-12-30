# ATG cycle 1144 — finite portfolio elimination and clock erasure

## Target and status

The exact conventional existential SAT-computation sentence D is unchanged. We investigate the P=NP branch and the missing bridge from ordinary extended Frege (EF) non-polynomial-boundedness to unprovability of D in ordinary PV1. This cycle proves a portfolio elimination theorem and identifies a precise obstruction to applying it to D. It does not establish the missing hypothesis or P vs NP independence from either bare truth scenario.

## 1. Finite and feasibly enumerable portfolios

Write V(F,a) for the polynomial-time marked CNF verifier and Correct(C,m) for the statement that search circuit C produces a satisfying assignment on every satisfiable valid formula of length at most m. All lengths and padded query lengths are represented in the same native encoding. For a polynomial-time constructible list L(1^m) of polynomially many polynomial-size search circuits, suppose PV1 proves

    forall m, exists C in L(1^m), Correct(C,m).

Then PV1 proves the correctness of one named polynomial-time search routine S. On F compute the list at m=|F|, evaluate every circuit on F and return the first verified satisfying assignment, or a default output if all fail. No need to determine which circuit is globally correct. If F is satisfiable, some globally correct listed circuit exists and hence one checked output succeeds. Open induction proves the scan (or a feasible Boolean OR and first-success selection). If F is unsatisfiable no output can pass V. Thus

    PV1 proves forall F,a (V(F,a) -> V(F,S(F))).

By Oliveira, Theorem 5.4, this implies polynomial boundedness of EF. Accordingly EF not polynomially bounded forbids any such provably correct portfolio. This is stronger than simply excluding every individual named algorithm: it excludes any proof of a finite disjunction of correctness assertions for fixed polynomial-time candidates, and even polynomial-size constructible length-dependent portfolios.

For a **fixed finite list of native decision-machine codes**, the claim also applies if the proof does not give a clock but gives, for every length window, at least one machine with actual correct terminating records on all inputs in that window. Apply C1139's nested Parikh lemma to obtain one fixed polynomial horizon H(m) bounding every required record for the selected machine. Since each first-terminal record is explicitly packed, elapsed time <= record length; simulate each fixed code up to H(m). To recover an assignment, run a separate decision-to-search self-reduction for each candidate, using the same candidate on all its queries. Use the horizon at a padded bound m' that covers all reduced formulas. Verify the final assignment. The actual raw parser and reductions still require the textbook object-theory bridge audited in C1139; Lean below proves only the portfolio logic. Merely having a correct member of the list *for each individual query* is insufficient: the constant yes and constant no machines cover every truth bit pointwise, yet are not guaranteed to recover a witness.

## 2. Finite adaptive strategies: certified low output support suffices

CK07's KPT witnessing of a PV1 proof of a fixed polynomial SAT search-circuit upper bound produces finitely many polynomial-time circuit candidates C_i(1^m,x_1,...,x_{i-1}), where x_i specifies a challenged formula and alleged witness. It proves the disjunction

    R(C_1,x_1) or ... or R(C_r(x_<r),x_r),

where R is the one-challenge correctness condition. Let L(1^m) be an explicitly constructible list of polynomially many polynomial-size codes. If PV1 also proves that each C_i lies in L for all legal histories, then PV1 proves that some listed circuit is correct against all challenges. Otherwise choose a failing x_1 for C_1, then a failing x_2 for C_2(x_1), etc. This uses only a fixed externally finite number of instantiations of classical existential elimination, not a collection principle for polynomially many counterexamples. Contradiction to the KPT disjunction.

Combining with Section 1 yields:

**Conditional obstruction.** If EF is not polynomially bounded, no PV1 proof of the SAT circuit upper bound may yield a KPT strategy whose candidate-code outputs have a PV1-certified, polynomial-time enumerable polynomial-size support, even for arbitrary finite adaptive rounds.

Equivalently, a uniform certified factorization of each output code through O(log m) summary bits with a PV function decoding the summary into the code suffices to obtain a portfolio: enumerate every summary bitstring, not every challenge history. Use an explicit fixed polynomial enumeration bound instead of trying to quantify an asymptotic big-O inside PV1. The factorization must hold in PV1, not merely in the standard model. This is an ATG-relevant target: a one-hot output incidence tensor has rank equal to support size, but rank alone does not produce an enumerable *certified* factorization. C1141 demonstrated a semantic rank-one normalization with certification as hard as proving the input tautology; the present result concerns whole circuit codes/strategies, not just per-formula assignment values. It also permits multiple low-support candidates and an entirely constructive portfolio method.

Under P=NP, a semantically small output support might be enumerable by NP search in the standard world, given a polynomial bound on support and challenges; this does NOT imply PV1 can prove the enumeration complete. Thus the certification gap survives. No theorem claims that all KPT strategies have the required property.

## 3. Clock erasure, exact source audit, and nested Parikh

Pinned revision a43302e52ce6fe3a8eaac525bddbfa85df1fcf55 was inspected at:
- PaperIOrdinaryVerifier.lean (ordinaryRawVerifierFormula, OrdinaryUDecI, OrdinaryTDecI, ordinary_TDec_UDec).
- PaperIActualDecisionSyntax.lean (ValidDecCodeI, TerminalI, ClockedTerminalI, rawValidCNFFormula).
- PaperIPrefixVerifier.lean (global verifier and cap constraint, lines 517–545).
- PaperITerminalFormula.lean (firstRecord, live flags), PaperIRankFormula.lean (static grammar).
- PaperIIBinarySharpSAT1071.lean (standard truth correspondence of BinaryTDec; actual proof presentation is specified SharpProvable, not automatically textbook PV1).

The exact source clock-free UDec restricts to valid raw CNFs; TDec to marked words and adds the variable degree/capped clock. The verifier formula only quantifies bounded number variables internally. The outer assignment existential in OrdinarySAT is syntactically unbounded, but the nonempty branch has |F|=3N+1, cap<=N and |A|=cap+2, and the empty branch has |A|=|F|=1. In the textbook length-sort representation this permits a PV term-bounded assignment quantifier, including its negative occurrence. All other witness variables of the static grammar and record can be moved into the local existential blocks. Hence the nested Parikh argument in C1139 applies to the local statement extracted from UDec **without** a variable clock degree or explicit polynomial-time certificate. The time bound comes from packed record length and cannot be inferred from the mere magnitude of a binary-encoded elapsed-time variable.

For reference, the nested bounding proof takes a model M in which all proposed simultaneous bounds B_k(a)=2^((|a|+2)^k) fail at a fixed a. Existence follows by compactness, since bounds increase. In a countably saturated elementary extension take the initial cut I=union_k [0,B_k(a)]. PV term length majorants ensure closure; universal closures of bounded axioms hold in I. For y in I choose j with y<=B_j(a). The failures for every k>=j give challenges x<=u(a,y) excluding w<=B_k(a). Saturation gives one such x excluding every w in I, and x lies in I because u(a,y) lies in I. The bounded matrix is absolute, contradicting the original unbounded witness statement in I. Therefore some simultaneous external exponent bound is provable. This is for T axiomatized by universal closures of bounded PV-language formulas; it cannot be applied to arbitrary strong theories or directly inside T+D.

Under the remaining object-calculus/encoding assumptions of C1139, even T|-UDec implies T|-NP subset P/poly and the local model collapse T=T2 for PV1 subset T subset T2. Since UDec is true classically (ordinary brute force), the clock-free sentence is independent in any strictly weaker T in that range, conditionally on that strictness; if NP is not in P/poly it is independent of full T2. The latter hypothesis does NOT make D independent; D is false and its negation could be provable. This is related to but distinct from the original P vs NP question. Clock erasure does not repair the full exact D implication's unresolved object-theory implementation; the source audit confirms the syntactic distinction and assignment bound, not a full Lean replay of textbook PV1.

## 4. Prior art and limitations

- Cook–Krajicek (2007), Consequences of the provability of NP subset P/poly: https://www2.karlin.mff.cuni.cz/~krajicek/steve.pdf (KPT and decision-to-search for correct circuits).
- Oliveira, Meta-Mathematics of Computational Complexity, Theorem 5.4: https://arxiv.org/abs/2504.04416 (fixed solver correctness implies EF polynomial boundedness).
- Krajicek, A note on SAT algorithms and proof complexity (2012): https://www.karlin.mff.cuni.cz/~krajicek/sat.pdf .
- BKO, Consistency of circuit lower bounds with bounded theories (2020): https://www1.karlin.mff.cuni.cz/~krajicek/consistency-lmcs.pdf (Parikh and circuit upper bounds).
- C1143 established the ordinary EF-hardness vs T2-certified hard family gap; earlier known collapse theorems mean no novelty claim for general bounded-arithmetic collapse. Portfolio elimination is an elementary but useful extension of the fixed-solver obstruction and targets a sharply defined missing proof. Novelty against the broader literature is not established.

Lean 4.26.0 checked seven abstract logical statements in Portfolio.lean. The finite regression script checks all 41,472 two-round three-candidate games (7,032 winning) and 2,048 binary-prefix oracle portfolio cases, plus the pointwise-cover counterexample. These are supports, not a Lean formalization of the native object-calculus or a proof of the complexity conjectures.

## 5. Next cycle

Investigate whether a KPT strategy arising from a proof of the exact native D has a provably enumerable output support on finite input windows, or whether one can obtain a nonuniform EF-certified candidate cover using the syntax of a hypothetical proof. In particular analyze the certificate complexity of the candidate-code mapping rather than mere semantic rank, and seek an explicit rank/representation obstruction or a new proof-complexity extraction theorem. If that route would simply restate the gap, turn to the P!=NP branch and examine almost-everywhere circuit hardness versus robust window constructions in genuinely different model classes. Continue research; no pause absent Patrick's instruction.
