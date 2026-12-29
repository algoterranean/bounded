# P versus NP independence in weak axiomatic systems

**Research assessment | December 29, 2026**

Prepared for Patrick Sullivan. Private research record; not a peer-reviewed publication.

## Executive summary

We distinguish four families of results pertaining directly to P versus NP, from the original weak two-sorted hierarchy to PV₁ and stronger theories. This report reviews the exact statements, proof ideas, significance, novelty and sensitivity to encoding.

**1. Unconditional nonprovability below PV₁.** Our conventional polynomial-time SAT-decision sentence is not provable in V⁰, V⁰(2), and the specified proper dense trace-theory chains and their unions. This result does not assume a complexity separation.

**2. Independence assuming P=NP.** Under P=NP alone, the same weak theories cannot prove either the conventional sentence or its negation. This is a direct two-sided conditional independence consequence of result 1.

**3. Independence assuming P≠NP and a retrieval or conflict-count premise.** Our conventional unannotated SAT-decision sentence is independent of TV⁰ and the specified binary PV₁ presentations under P≠NP together with PCM or IO-US. It therefore transfers to the standard weaker two-sorted theories included in TV⁰, as well as our constructed subtheories, in the corresponding language.

**4. Further conditional routes and standard-equivalent formulations.** Additional results weaken or alter the auxiliary hypotheses, extending exact conventional independence under bespoke assumptions to stronger arithmetic. Certified counterexample and bounded-annotation formulations obtain other independence consequences using P≠NP alone or ordinary one-way functions, but their equivalence to unrestricted conventional P versus NP is established in the standard model, not in every target theory.

**Central distinction.** There is no unconditional two-sided independence theorem here for the unrestricted conventional sentence. Nor has the project yet proved that unrestricted conventional P versus NP is independent of V⁰ or PV₁ from the sole assumption P≠NP. The other results are meaningful precisely within their stated hypotheses and formulations.

**Encoding robustness.** The first two results rule out even a clock-free uniform genuine terminal solver, so their positive nonproof is robust to a change of clock representation. Result 3 has explicit proof transfers across multiple concrete arithmetic presentations. Result 4 includes more representation-sensitive statements. A general alternative encoding can inherit independence only through a proved equivalence in the target theory (or separate suitable one-way transfers in each direction). A dedicated encoding analysis follows the four results.

---

## 1. Unconditional nonprovability below PV₁

**Theorem (Paper I).** Let D be the actual existential machine/degree assertion that one legal deterministic machine has a genuine first-terminal correct YES or NO computation history, within a polynomial clock, on every represented marked input (with the specified malformed-input conventions). In standard arithmetic D is equivalent to P=NP.

Let W be the specified proper weak trace theories: V⁰ with subpower trace-prefix grants, the parity-base extension V⁰(2) with those grants, and the proper single-prime companion chains and their unions (one characteristic at a time). Their applicable true universal pure bounded-number axioms can be included. Then

> W ⊬ D, unconditionally.

The standard V⁰ and V⁰(2) are included by actual proof inclusion. A similar nonproof applies to the specific mixed-prime resource stages contained within the proper bare interpreter stages. It does not apply indiscriminately to the union over all primes or all theories intermediate between V⁰ and TV⁰.

**Proof sketch.** Construct a term-generated hull of an elementary extension of genuine standard arithmetic in which shallow functions supply the specified subpower traces but omit a particular full computation. Over a fixed characteristic p, a different-prime residue scan cannot be computed by the available low-degree approximants. In the bare subpower setting use the corresponding hard genuine native computation. The construction arranges the omission to survive a finite tuple of numerical parameters. For each prospective deterministic SAT-decider code and degree, appoint a bounded numerical position in an actual family of trace-existence CNFs. If the candidate were correct and supplied actual terminal histories on every represented input, those certificates would produce either an impossible endpoint or a first transition that constructs the missing trace. Compactness realizes the requirements simultaneously. This yields a model of W satisfying ¬D. Its proof-theoretic consequence is W ⊬ D, without assuming the standard truth value of P=NP.

**Stronger clock-free consequence.** UDec is the corresponding all-valid-CNF correct terminal-decision assertion with no polynomial clock. It is standard true by exhaustive finite search. The same appointment construction yields W ⊬ UDec and soundness yields W ⊬ ¬UDec. Hence UDec itself is unconditionally independent. Any alternative positive polynomial-time SAT assertion that internally implies this UDec is also unprovable in W.

**Significance.** High: a whole specified weak hierarchy cannot establish the existence of an actual uniformly correct polynomial-time SAT decider, even if P=NP turned out to be true. The clock-free consequence identifies a genuine missing-computation obstruction rather than an idiosyncratic exponent comparison.

**Novelty and limitations.** The fixed-characteristic lower bounds and compactness/trace techniques have classical antecedents; Sazonov's verified-acceptance work is relevant. The specific combination of actual terminal histories, finite appointments and the dense trace chains is the potentially distinctive contribution. This is not a new circuit lower bound or unconditional independence of conventional D. The full TV⁰ theory supplies the polynomial traces that this proof omits.

**Sources:** [Paper I, Theorems on conventional nonprovability and clock-free decision](https://github.com/algoterranean/bounded/blob/main/papers/PAPER_I_Trace_Independence_Rev1079_Expanded_Diagrams.pdf); [Paper III, trace hierarchy](https://github.com/algoterranean/bounded/blob/main/papers/PAPER_III_Trace_Resource_Hierarchies_Rev1080_Pareto_Diagram.pdf); [Cook–Nguyen, Theories for TC⁰ and other small complexity classes](https://lmcs.episciences.org/2257).

---

## 2. Conventional independence assuming P=NP

**Theorem (direct consequence of Paper I).** Suppose that P=NP is true in standard arithmetic. For each weak theory W covered by result 1, the exact conventional D sentence and its negation are both unprovable:

> P=NP ⇒ (W ⊬ D and W ⊬ ¬D).

Only one external complexity assumption is used. The weak scope includes the proper rational trace stages and their unions, V⁰, V⁰(2), and the separately constructed fixed-prime companion stages. Do not infer this consequence for the unrestricted TV⁰ or PV₁ endpoints from Paper I alone.

**Proof sketch.** Result 1 supplies a nonstandard model H of W in which D is false. Under the external assumption P=NP, the standard natural numbers satisfy W and D: a fixed standard polynomial-time SAT algorithm compiles into our actual finite deterministic table model, and its complete traces exist. The standard model refutes ¬D, while H refutes D. By soundness of first-order deduction neither statement is provable in W.

This is a model comparison, not an argument that P=NP is false or that the theory is inconsistent. The assumption determines which side is standard true. If actual P≠NP holds instead, both the standard model and the constructed H refute D, so this argument supplies only the positive nonproof. A separate D-positive model is then necessary for independence.

**A useful way to visualize the two cases.**

> Standard P=NP: standard model ⊨ D; constructed H ⊨ ¬D. Independence.

> Standard P≠NP: standard model ⊨ ¬D; constructed H ⊨ ¬D. Other direction still needed.

**Significance.** This is a genuinely conventional, single-assumption conditional independence theorem for several weaker arithmetic presentations. It is a meaningful result even if researchers believe its premise is false, since it rigorously describes the limits of those systems in the equality world.

**Novelty.** The two-sided conclusion follows immediately from the model theorem in result 1 and standard soundness; it is not an independent new proof technique. Its contribution rests on the novelty and exact scope of result 1. The complexity assumption P=NP is not the consensus expectation, so this should not be marketed as resolving the more compelling P≠NP case.

**Encoding assessment.** If an alternate D' is standard-equivalent to P=NP and provably implies UDec in W, then W cannot prove D'. Under standard P=NP it cannot prove ¬D' either. This transfers the result to a defined class of genuine computation encodings without needing an arbitrary claim of equivalence. It does not cover all syntactically unrelated statements that happen to have the same standard truth value.

**Sources:** [Paper I, explanation following the conventional positive nonprovability theorem](https://github.com/algoterranean/bounded/blob/main/papers/PAPER_I_Trace_Independence_Rev1079_Expanded_Diagrams.pdf); [Oliveira, Meta-Mathematics of Computational Complexity Theory](https://arxiv.org/abs/2504.04416).

---

## 3. Conventional independence assuming P≠NP and PCM or IO-US

**Theorem (Paper II).** Assume P≠NP and either PCM (the partial conflict-count dichotomy) or IO-US (infinitely-often unary search). For the actual polynomial-clock deterministic SAT terminal sentences in the verified presentations,

> (P≠NP) ∧ (PCM ∨ IO-US) ⇒ TV⁰ ⊬ D_old and TV⁰ ⊬ ¬D_old.

The analogous two nonproofs hold for the literal formed two-sorted VPV presentation and the actual checked binary SharpPV and PrintedPV presentations, with their own compiled D sentences. All have standard truth exactly P=NP. No further compiler-existence premise appears in this specific formal theorem.

**Additional hypotheses.** IO-US states that every ordinary polynomial-time unary CNF generator with infinitely many satisfiable outputs has one ordinary polynomial-time assignment finder succeeding at infinitely many such indices. PCM requires, on each infinite polynomial-time-decidable unary neighborhood, either an infinitely successful witness finder, or a refined neighborhood with partial computable upper bounds on the finite numbers of conflicts for each individual search routine. IO-US implies PCM; neither is derived from P≠NP alone. These are substantive non-consensus hypotheses.

**Proof sketch.** Fix the canonical finite-parameter polynomial-time hull. To construct a positive model of D, one actual solver must obtain compatible positive witnesses or negative certificate records for every represented raw formula, including newly generated terms. On a neighborhood of unary parameters, PCM allows a finite-stage effective learner to flag bad conflict-count specifications; valid specifications have an unbounded sequence of safe progress records. The accepted certificate checker validates actual finite learner and membership records and checks the first finitely many witness routines against the formula. The chosen hull supplies certificates covering represented formulas while negative commitments avoid every represented satisfying witness. A deterministic compiled solver returns the correct genuine terminal verdict on every represented input, with a represented polynomial-clock certificate. The model satisfies the specified TV⁰ and binary presentations, hence refutes provability of ¬D. Standard P≠NP refutes D and therefore its provability.

**Scope below PV₁.** The TV⁰ result transfers by ordinary proof inclusion to the usual two-sorted hierarchy V⁰ ⊆ V⁰(2) ⊆ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VP=TV⁰, and the trace subtheories actually included. The inclusions are not all known strict. This is an actual old-language application, not an automatic identification of arbitrary single-sorted alternative encodings with TV⁰.

**Significance.** High: this is a two-sided conventional independence statement at the polynomial-time endpoint, and thus covers the canonical weaker systems under the same assumptions. The exact multiple-presentation verification is valuable.

**Novelty and limitations.** The compatible-certificate model criterion and finite conflict-count learner are potentially distinctive; polynomial-time hulls, witnessing and related proof systems are classical. The auxiliary premise is the main obstacle, not a minor technicality. The project also has a paper-level relative-oracle limitation against assuming this sort of premise merely from hardness. It does not follow that P≠NP alone yields conventional independence.

**Sources:** [Paper II, Partial Counts Suffice and Exact Formal Endpoint Independence](https://github.com/algoterranean/bounded/blob/main/papers/PAPER_II_Conditional_SAT_Independence_Rev1079_Expanded_Diagrams.pdf); [Cook–Nguyen hierarchy](https://www.cs.toronto.edu/~sacook/banff_survey.pdf#page=29); [Oliveira, survey and Open Problem 5.3](https://arxiv.org/abs/2504.04416).

---

## 4. Further approaches: exact conventional independence

**4A. A weaker unary retrieval condition (ROOT2007).** Assume P≠NP plus IO-A-US, the enlarged explicit time-scale version of the infinitely-often positive unary witness-retrieval premise. Then the ordinary native unannotated terminal sentence D is independent of PV₁+U_FP. This is a paper-level extension of the earlier retrieval route.

**Proof sketch.** Define a computable slow diagonal growth scale A(n) dominating each separately fixed iterated-log/exponential search rate, while every fixed finite iteration remains subexponential. Close a generated hull under the resulting time-resource algebra and arrange the actual witness retrieval obligations on that scale. Construct one literal deterministic candidate with a nonstandard internal clock degree, observing actual terminal histories for generated raw formulas. The model realizes D; standard hardness refutes D in the standard model.

**Significance and novelty.** This removes the need for a separate negative-proof-size or optimal-proof-system premise from the direct model argument, and targets the precise conventional statement. It is an incremental refinement of our earlier IO-T_iter-US route, not a familiar complexity separation sufficient for independence. Some strong measure/NP-machine hardness hypotheses conflict with these positive-only retrieval premises. Do not claim a full native compiler or new proof of IO-A-US.

**4B. A subexponential runtime-envelope result (A2277).** Assume P≠NP and one fixed ordinary deterministic SAT algorithm with eventual native elapsed time t(n) ≤ E_h((L_h(n))^C), for fixed standard h≥1 and C≥2. E_h denotes h-fold binary exponentiation and L_h h-fold binary logarithm, with harmless integer/small-input conventions. For h=1 the envelope is quasipolynomial. Under these hypotheses, the ordinary internally clocked D is independent even of full T₂ and the true universal bounded LPV theory U_b.

**Proof sketch.** In an elementary nonstandard ambient model, choose an internal unary degree of length m. Use a full initial length cut closed under all fixed polynomial operations and repeated application of a monotone runtime/record envelope H. For every fixed iterate H^k(m), the stipulated finite iterated-log growth gives t(H^k(m))<2^m eventually. Hence the actual SAT solver's complete history on any represented input fits the internally permitted degree, and the full cut contains all ambient bounded witness words. It satisfies D and every true universal bounded LPV axiom. The standard model refutes D by P≠NP. This argument is not valid for arbitrary subexponential upper bounds.

**Significance and novelty.** The result reaches more arithmetic than the earlier endpoint theorem, while giving a precise growth condition. It is an exact specialization of our previously derived full-cut criterion, not the first general theorem about such cuts. The premise contradicts the usual Exponential Time Hypothesis (ETH) and is not a consensus assumption; this limits practical relevance to the main program.

**Encoding assessment.** Both variants retain an actual deterministic machine and genuine terminal histories without extra instance-specific annotations. They remain scoped to the native statement, compiler conventions and theory presentations in their proof notes. The stronger-paper proofs do not have the same full kernel-checked implementation as Paper II.

**Repository records:** C2001_C2008/ROOT2007 and C2273_C2280/A2277; December 29 independence review, §7. See also [Oliveira's survey of formalizations and unprovability](https://arxiv.org/abs/2504.04416).

---

## 4. Further approaches: narrower and standard-equivalent statements

**4C. Fixed-degree SAT lower-bound independence.** Under P≠NP alone, for every separately fixed standard integer j≥2, the literal SAT-search failure-history lower statement L⁺_j is independent throughout the specified bare proper V⁰ trace stages and their union. The implication ¬D → L⁺_j itself is independent there unconditionally. The common hard model satisfies ¬D and ¬L⁺_j, while ordinary SAT hardness implies standard truth of L⁺_j.

**Proof sketch.** A finite hard matching computation and short-trie/long-branch native program ensure that any proposed actual counterexample witness would contain an omitted trace. The term-hull construction omits all such traces. In standard arithmetic, existence of a polynomial-time SAT search strategy contradicts P≠NP, supplying the appropriate lower-bound truth under the stated assumption.

**Significance and novelty.** Fixed-degree SAT independence is more targeted than the classical nonproof of generic circuit lower bounds. The companion proof verifies actual machine and source reduction interfaces, as well as the independence of the standard-true implication. Nevertheless L⁺_j only excludes the fixed clock; it is not equivalent to P≠NP. The independent bridge proves that standard implication cannot simply be assumed inside weak arithmetic.

**4D. Certified P≠NP and bounded-annotation P=NP.** Under P≠NP alone, a totality assertion Δ_C requiring a genuine explicit failure receipt for every proposed polynomial-clock deterministic SAT solver is independent of S₂¹+U_FP. Under ordinary one-way functions (OWF) alone, Anno, the assertion of a deterministic SAT machine with one numerical annotation-length bound B and genuine terminal histories, is independent of S₂¹+U_FP under the stated native and mathematical interfaces. Each statement has the exact indicated complexity-class meaning in the standard model.

**Proof sketch.** A hypothetical proof of Δ_C gives, via true-universal elimination and Buss witnessing, a feasible counterexample-receipt finder. An actual self-specialized machine defeats the nominated receipt. For Anno, use the signed-pack model that preserves one signature authority and jointly schedules all represented SAT rosters. A multi-precision sampling argument excludes later unsafe witnesses and nonce stripping protects discarded private tokens. A deterministic validator returns YES on a valid satisfying assignment, NO on a safe signature and UNKNOWN otherwise. A numerical B can dominate the lengths of all represented annotation words without a represented word of length B. In standard arithmetic B is a constant, so all annotations may be enumerated; internally that enumeration need not exist.

**Significance and novelty.** The certified result is particularly close to the sole P≠NP objective; the signed-pack model under ordinary OWF is our strongest potential new construction in Paper B. Classical constructive separation, witnessing, and cryptographic proof-complexity results overlap. Full cryptographic model, compiler, and induction verification remains a pre-submission task. Neither statement is established to be provably equivalent to conventional D or ¬D.

**Sources:** [Paper I, fixed-degree bridge](https://github.com/algoterranean/bounded/blob/main/papers/PAPER_I_Trace_Independence_Rev1079_Expanded_Diagrams.pdf); [Chen et al., Constructive Separations](https://doi.org/10.46298/theoretics.24.3); [Carmosino–Grosser, Witnessing the Gap](https://eccc.weizmann.ac.il/report/2025/045/); [Rompel, Secure Signatures](https://www.cs.princeton.edu/courses/archive/spr08/cos598D/Rompel.pdf). Local Paper B has exact statement and proof-scope details.

---

## Appendix: encoding robustness and publication boundaries

**The general issue.** Standard equivalence and equivalence provable in a weak theory are different. If T proves D↔D', then independence of D transfers to D'. If T proves only D'→D, nonprovability of D transfers to D', but nonprovability of ¬D need not transfer to ¬D'. Different directions are required. An encoding can introduce conditions (explicit histories, a fixed degree, auxiliary input, numeral-versus-word bounds) whose equivalence the weak theory cannot prove.

**Result 1 — robust within a defined class.** The clock-free UDec result is stronger than merely defeating one polynomial-clock encoding. An alternate D' that provably implies correct terminal-computation totality UDec in W inherits the positive nonproof. A different formalization that lacks that implication does not automatically inherit it.

**Result 2 — same robustness, with standard truth.** If D' has standard meaning P=NP and provably implies UDec in W, result 1 plus standard P=NP yields independence of D'. This demonstrates a genuinely nontrivial family of covered encodings, not universal representation invariance.

**Result 3 — explicit cross-presentation verification.** Paper II formalizes actual formed two-sorted, old two-sorted and binary presentations. It supplies both nonproofs for their literal compiled sentences. This rebuts the objection that the theorem only holds in one peculiar implementation of a machine. It does not prove equivalence for every possible encoding of machine totality, nor does it settle Oliveira's different fixed named-function question.

**Result 4 — variable robustness.** The IO-A-US and runtime-cut results address unannotated conventional D in the exact native representation. The fixed-degree statements L⁺_j are deliberately narrower; explicit counterexample receipts can require large represented histories even on easy mathematical instances. The annotation version has a standard constant bound, which may be nonstandard in a model. The proof of an internal equivalence, not simply a standard interpretation, is the central missing bridge.

**Recommended next theorem.** Define a family of natural deterministic SAT encodings with explicit machine simulation and terminal verification. Prove in each target theory that both versions can construct the required histories and clock witnesses with bounded overhead, then prove D↔D' in that theory. A weaker but already valuable statement proves D'→UDec for a broad family and transfers the unconditional positive nonproof. This would strengthen the publication from a result about certain sentences to a result about a specified representation-invariant class.

**Publication judgment.** None of these encoding cautions invalidates a correctly proved theorem. They delimit the claim's scope. The strongest defensible claim is conditional independence of a specified conventional genuine-terminal SAT-decision statement across verified presentations, plus unconditional one-sided nonproof for a broader family below PV₁. Avoid claims of independence for every formalization, conventional P≠NP from P≠NP alone, or all systems strictly below PV₁.

**Verification.** Paper I's specified positive nonproof, fixed-degree bridge and clock-free transfers and Paper II's exact PCM/IO-US endpoint theorem have recorded Lean formalizations. Later IO-A-US, full-cut, certified and signed-pack results involve external mathematical arguments and component checks; not all are end-to-end formalized. Research remains paused; no public push or submission.

