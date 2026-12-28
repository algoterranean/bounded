# Z1710 — S₂¹ existential-elementary alternation gives directed safe certificate coverage, not yet a single verifier

**Scope.** We pursue the all-model conservation route of ROOT1703, retaining the ordinary native D target. The new structural result extends every universal-T model to S₂¹(PV)+T with an externally countable increasing family of individually safe operational verifiers covering every internally negative key (including exact internal resource caps per family member); all old existential-open truths and omissions remain unchanged. Finite menus merge into one fixed-code verifier with parameters. This gives a precise sufficient finite-cover condition for full NCO_safe in S₂¹, and an exact simultaneous new-negative counterexample if one tries to use elementary saturation without establishing that condition. It does NOT give full single-code NCO_safe in S₂¹, or original deterministic D under P≠NP/NP≠coNP. All-model result is for the operational encoding, not arbitrary fixed-degree NDTM equality.

## 1. Relative Π₂-open conservativity of S₂¹(PV) and existential-elementary embeddings

Work in full LPV, with ordinary PV₁ universal open axiomatization. The standard Buss theorem S₂¹(PV) is ∀Σ¹_b(LPV)-conservative over PV₁; Parikh bounds any unbounded existential witness in a proved ∀x∃y open statement by a fixed LPV term. Thus S₂¹(PV) is Π₂-open conservative over PV₁. Primary sources: Buss, *Bounded Arithmetic* (thesis, §6.2, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/Buss_Thesis_OCR.pdf); Krajíček, *Bounded Arithmetic, Propositional Logic and Complexity Theory*, §5.3 (https://www2.karlin.mff.cuni.cz/~krajicek/kniha.pdf), S₂¹(PV) and conservative witnessing; Jeřábek, arXiv:1809.10718 Cor.2.3 (https://arxiv.org/pdf/1809.10718) for the related unbounded-quantifier Parikh conservativity. We use the proof-theoretic conservation, not merely existence of standard correct algorithms.

Let T be ANY universal open LPV theory extending PV₁. Then S₂¹(PV)+T is also Π₂-open conservative over T. Proof: if S₂¹+T proves ∀x∃y θ(x,y) open, take only finitely many extra universal axioms ∀z_i γ_i(z_i) from T. By deduction, S₂¹ proves

    ∀x ∃y,z_1,...,z_k [ θ(x,y) ∨ ¬γ_1(z_1) ∨ ... ∨ ¬γ_k(z_k) ].

Unused tuple slots may be set to 0; finite tuple pairing feasible. This is Π₂-open, hence provable in PV₁. The original universal axioms eliminate their disjuncts in T, yielding desired consequence. T need not be standard-sound.

For every M⊨T, S₂¹(PV)+T+UD(M) is consistent, with UD(M) the full universal open diagram with named parameters (ROOT1703). Otherwise finitely many clauses ∀z δ_i(z,b), including signed atomics, would give a proof in S₂¹+T of the Π₂-open statement ∀b∃z ¬∧δ_i(z,b), after abstracting the finitely many named parameters. By relative conservation T proves that statement, contradicted by the actual b in M. Compactness embeds M into N⊨S₂¹(PV)+T preserving and reflecting all ∃open formulas with old parameters. Thus all its old internally negative SAT cases stay negative as do all old fixed-checker omissions. No complexity premise, no cofinality or cardinality promise.

## 2. Alternating completion construction

Start arbitrary M₀⊨T (in particular the protected U_FP hard anchor model when desired). By §1 extend it ∃open-elementarily to S₀⊨S₂¹(PV)+T. By ROOT1703 extend S₀ ∃open-elementarily to P₀⊨T+NCO_safe. Record the represented tuple v₀=(program,parameter,positive unary degree) witnessing NCO_safe there, with its unbounded acceptance soundness.

Repeat:
- P_i via §1 → S_{i+1}⊨S₂¹(PV)+T by ∃open-elementary embedding;
- S_{i+1} via ROOT1703 → P_{i+1}⊨T+NCO_safe by ∃open-elementary embedding with witness v_{i+1}.

Identify copies under embeddings, take increasing union U. For each i, P_i and S_i embed into U ∃open-elementarily: witnesses in U occur at a finite stage, and successive reflection returns them to any earlier stage. Universal T axioms hold under increasing unions. All v_i remain genuinely safe in U, because violation (an accepted operational trace and a valid F witness) is one existential-open formula in the old v_i parameters. For every F negative in U choose a stage P_i containing F. It was negative there (positive witnesses persist). Its v_i supplies actual accepted certificate and trace obeying its own represented internal cap, which persist as open facts into U. Conversely each v_i is safe on ALL U keys, not just old keys. No assumption one v_i already covers all U.

### Why U really models S₂¹, despite the intermediate PV stages

Use the equivalent strict-prenex Σ¹_b-PIND axiomatization over PV₁ in LPV. A strict Σ¹_b formula can be written ∃w≤t(x) θ(x,w) with sharply bounded θ. Replace sharply bounded θ by its ordinary PV characteristic function (the usual fixed bounded scan; sharply bounded induction available in PV). Then it is an existential-open formula. Standard strict-prenex PIND suffices for S₂¹: see Buss, *Bounded Arithmetic I: Provably Total Functions*, slide 21, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Caleidoscope/talkslides3.pdf (ssΣ_i^b-PIND equivalent axiomatization); pairing combines the fixed finite existential tuple. We do not assume an induction principle with arbitrary unbounded quantifier matrix.

For any such A(x,b) and parameters in U, suppose induction on notation failed in U: A(0,b) true, ∀x(A(half x,b)→A(x,b)) true, yet ¬A(a,b) for some a. Choose S_j containing a,b. Because S_j→U is ∃open-elementary, the same truth values A(0,b) and ¬A(a,b) hold there; moreover for every x∈S_j, both A(half x,b) and A(x,b) have the same truth values as in U, so the step holds in S_j. Contradiction S_j⊨S₂¹. This proves S₂¹ of U using the existential-elementary embeddings, not the invalid assertion that arbitrary cofinal substructure chains preserve bounded induction. Full bounded-elementarity or elementary embeddings were never required.

Under P≠NP begin with the protected banked model M₀ of ROOT1695; all old checker omissions persist into U. Thus S₂¹(PV)+U_FP is compatible with this **directed externally indexed safe-verifier cover** of every negative input while the same old internally UNSAT anchor still has no absolute proof in any fixed standard-sound checker. This is weaker than one internally uniform verifier; no standard class equality inference.

## 3. Finite safe menus really merge into one actual parameterized verifier

Let finitely many represented tuples v_i be unconditionally safe in any such model. Encode them into one explicit represented table p by fixed FP pairing (external number of entries finite). Define a FIXED standard FP program on p,F,c which parses c as (index i, previous guess z, previous evaluation history h), retrieves actual v_i and checks the original operational acceptance Eval(e_i,p_i,F,z,h). This is the fixed local *trace verifier*, not a universal execution of a possibly nonstandard Cobham program. If its original degree cap is desired, check it too; no cap test is needed for safety because each v_i has unbounded soundness. Every represented accepted c gives an accepted actual old trace, hence F negative. If one old code accepts F, construct the merged certificate by represented pairing and the genuine canonical evaluation trace of this fixed local checker by FP operations. The forward/reverse check for fixed standard program is ROOT1695 §1 and A1690; native 5-tape physical local checker transfer uses the actual fixed native scan compiler interface Z1691 (no universal code correctness axiom). All prior successful acceptance data survive.

For finite old cap degrees, take a larger represented unary degree dominating a fixed polynomial in the old degree lengths and explicit parameter/table sizes. For example |u_new| = C(∑|u_i|+|p|+2)^C with fixed sufficiently large C, explicit via fixed length multiplication. Actual accepted payload from an old cap has each field size≤(|F|+2)^{|u_i|}; new encoding and fixed local-checker trace take polynomial in those explicit sizes plus |p|+|F|. With base≥2, these lengths obey the larger cap; use the true universal fixed capped-PowLE inequalities in U_FP, or ordinary elementary cap proof schema. No materialized variable exponent word. Thus in the U_FP case finite menu union respects both soundness and degree-bounded completeness wherever any member accepts. In the general T case the same holds with the ordinary verified cap inequalities. We may replace v_i records by accumulated finite menus so that accepted-key coverage is increasing with i (not necessarily strictly).

This operation is not deterministic negative certificate selection: the merged checker is given an index, actual old certificate and trace. Guessed payload can be huge and degree nonstandard. The model has many machines/parameters, but only finitely many can be explicitly packed by a fixed pairing term without further information.

## 4. Exact single-code gap: finite-cover or simultaneous omitted new key in elementary saturation

Write Cov_i(F) for “there is an accepted certificate/trace within the merged i-menu degree cap”. This is existential-open with parameter v_i. The union U satisfies externally

    every negative F is in at least one Cov_i, and every Cov_i input is negative.

If some finite menu is complete on all of U, §3 gives one actual NCO_safe witness in U, hence full NCO_safe in S₂¹(PV)+T. Under NP≠coNP and T=U_FP this would give genuine independence from S₂¹+U_FP (soundness excludes standard-false NCO, model excludes its negation). This is an exact sufficient condition; no proof finite covering occurs.

Otherwise form the single-variable countable type over U

    Legal(F),
    ∀w ¬Val(F,w),
    { ∀c,h ¬CappedAccept(v_i,F,c,h) : i∈N }.

Every finite fragment has a witness in U: choose one negative F missed by the largest index in that finite list (or its merged menu). The type omits all the old covered cases simultaneously. By compactness there is an ELEMENTARY extension U* of U realizing it (and every countably saturated elementary extension realizes it). U* remains S₂¹(PV)+T and all old verifier soundness and protected omissions persist. Yet it contains one new negative raw key with no accepted certificate within ANY of the old countably many caps. It cannot be an element of U, by old directed coverage. If the directed construction instead uses unbounded acceptance (drop cap in Cov_i), the same argument works exactly if no finite menu covers U even without caps, and the new F then has no old accepted certificate at all. Do not conflate these two types if capped completeness fails but an uncapped old menu might cover.

Therefore one cannot simply take an elementary saturation to collect all the old codes into one represented code and infer full coverage. Even if one can pack the old infinitely many tuples into an internally finite safe table in a larger model (finite fragments realizable by finite menus, unbounded soundness preserved for old codes), the table parameter may generate new raw F, and saturation can add a key not covered by any old entry. It could happen that new entries also cover new keys, but that is exactly a new global completeness assertion; it is not supplied by merely preserving the old universal diagram. Countable saturation would force finite coverage only IF infinite old-code coverage also survives on the saturated model, the missing property.

## 5. Relevance to deterministic D and a resource obstruction on protected fuel

If D followed from NCO_safe over ordinary PV, ROOT1703 would imply D is Π₂-open conservative and every T-model admits an existential-open elementary extension satisfying D. This is a useful exact necessary condition for a proposed logical bridge; not a proof it is false. The intermediate model U here lacks any reason for one represented *negative selector* Search(p,F). Even knowing that every F eventually has a certificate from some external stage does not let a native machine identify that stage or retrieve its parameter.

There is also an actual resource obstacle to the most tempting uniform exhaustive conversion. In the common protected model pick the old A of variable capacity v. Any represented explicit fuel word L with |L|≥2^v supplies a fixed ordinary FP exhaustive assignment-or-resolution-refutation procedure (D1609), since every v-bit assignment can be enumerated in time polynomial in explicit |L|+|A|, falsified clauses selected, and full binary blocking refutation constructed if no assignment. Its actual checked output is a marked A witness or a checked resolution/ER refutation; this is impossible by preservation of old omissions. Equivalently this standard-true universal implication for the fixed bounded explicit-fuel generator belongs to U_FP. Hence no such word L exists in U or any ∃open-elementary extension of the protected model. In particular ROOT1703's optional common numeric certificate cap B is not an actual 2^B-bit search-fuel word: whenever B≥v, adding that much explicit fuel necessarily violates protection. A numeric bound alone cannot authorize deterministic exhaustive enumeration, even in S₂¹ and even if NCO's local verifiers are unconditionally safe in the model. This says nothing about a smarter relative selector or certificate words much shorter than v; it isolates the exact failed brute-force inference.

No implication from NP≠coNP to such a model-relative deterministic selector is established. Existing Z1702 sufficiency (one fixed FP selector or logarithmic whole-certificate cap) would give D without requiring positive witness search; still absent. D remains open in ordinary PV or stronger under the user's minimal premises.

## Verification scope

Logical finite-cover/compactness and union arguments rely on standard model theory, Buss/Parikh, and ROOT1703's relative compiler theorem. No complete proof-theory mechanization is claimed. Supporting Lean checks below cover finite menu logical safety, existential elementarity propagation and the induction-failure transfer, not a formal S₂¹ model encoding. No commit/push.
