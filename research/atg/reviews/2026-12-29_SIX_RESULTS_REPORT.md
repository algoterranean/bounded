# Six independence results in bounded arithmetic

**Research findings | December 29, 2026 | Cycles 1897–2376**

Prepared for Patrick Sullivan. Private research record; not a peer-reviewed publication.

## Executive assessment

Today's 480 recorded cycles produced six central families of independence theorems and operational constructions worth consolidating into the two working manuscripts. This report preserves their original numbering, and distinguishes what a theorem says in standard arithmetic from what a weak theory actually proves.

**1. Full bounded-arithmetic total-search independence.** Under the TFNP no-complete-problem conjecture, a true polynomially verifiable total-search statement is independent even of full T₂ with true universal-open FP axioms. An infinite strict hierarchy follows.

**2. Certified P≠NP independence.** Assuming P≠NP alone, explicit computation-failure totality formulations that mean P≠NP in standard arithmetic are independent of S₂¹+U_FP.

**3. NP versus coNP independence.** Under NP≠coNP, an internally quantified certificate-completeness formulation is independent of PV₁+U_FP; ordinary one-way functions permit a stronger S₂¹ construction.

**4. Proof-system completeness and simulation.** Every fixed standard sound complete refutation system has an independent completeness sentence in S₂¹+U_FP if P≠NP. Known proof-length lower bounds give unconditional examples in full T₂+U_FP.

**5. Randomized bounded-arithmetic total search.** The NP-machine hypothesis plus PH noncollapse gives a true total NP-search statement independent of APC₁+U_FP.

**6. Annotated deterministic P=NP independence.** Ordinary one-way functions suffice for independence of a precise bounded-annotation SAT-decision sentence from S₂¹+U_FP.

**Publication assessment.** Paper A combines #1, #4 and #5; Paper B combines #2, #3 and #6. Paper B's signature-based model is the best candidate for a distinctive contribution, subject to comprehensive independent proof review. Paper A's strongest technical section is the sparse-hardness randomized-search theorem. Its larger structural claims have substantial classical antecedents.

**Critical limitation.** These six findings are not a proof of conventional annotation-free P versus NP independence under P≠NP alone. The separately recorded conditional results for the conventional sentence still require additional, non-consensus retrieval or runtime assumptions. The broad research loops remain paused.

---

## 1. Full bounded-arithmetic TFNP independence

**Status:** Conditional independence; Paper A. Research record L2374 (C2374).

**Statement.** Let U_FP be the true universally closed open sentences in the ordinary polynomial-time function language. Assume the conjecture that TFNP has no complete problem under polynomial-time many-one search reductions. Then there exists an actual polynomially balanced, polynomial-time verifiable total relation R(x,y), with true bounded totality sentence Θ_R = ∀x ∃y ≤ t(x) R(x,y), such that

> T₂ + U_FP ⊬ Θ_R     and     T₂ + U_FP ⊬ ¬Θ_R.

The same holds for each included finite Buss level. Moreover, successive true bounded totality sentences can be adjoined to produce a countably infinite strict chain of deductive theories above T₂+U_FP. The provably-total search classes strictly increase at each stage.

**Meaning.** Even if the theory is supplied with every true universally quantified open fact about feasible computations, there may still be a true assertion that every instance of a particular efficient-verification search problem has a solution which that theory cannot establish.

**Proof sketch.** A finite proof uses only finitely many true universal-open axioms. Deduction replaces those axioms by alternative tagged counterexamples. Parikh's theorem bounds the combined existential witness in the underlying bounded theory. In standard arithmetic the alternative counterexample branches are impossible, so projecting the base-theory search witness solves R. This identifies the provably-total class with the ordinary search-reduction closure of the base class. A sound recursively enumerable bounded base theory (not the generally non-recursively enumerable U_FP extension) has an externally complete search for its own provably-total tasks (use guarded verifier/proof descriptions and explicit clocks). If every TFNP problem reduced to that search, it would be TFNP-complete, contrary to the conjecture. Standard truth excludes a proof of the negation. Repeat after each finite true addition.

**Significance.** High: this reaches all finite Buss levels simultaneously, and demonstrates systematic growth rather than a single example. It is a conditional finite-incompleteness result about genuine total search, not a P/NP separation or a proof of the TFNP conjecture.

**Novelty and caveats.** Low-to-moderate incremental novelty. Pudlák already gives the central base-theory mechanism; witnessing under true universal extensions is also established. The exact closure formulation and iterative chain are useful refinements. The chosen R is nonconstructive; no effective selection, density, continuum-family claim, named hard problem, or extension to all true bounded axioms U_b follows.

**Primary references:** [Pudlák, Incompleteness in the finite domain, §4, Lemma 4.1](https://users.math.cas.cz/~pudlak/inco.pdf#page=26); [Krajíček, Proof Complexity Generators, §9.5](https://www.karlin.mff.cuni.cz/~krajicek/k4.pdf#page=136); [Thapen, How to fit large complexity classes into TFNP](https://users.math.cas.cz/~thapen/TFNP_STOC_25.pdf).

**Repository evidence:** continuation/C2369_C2376/L2374; Paper A, relative total-search closure and conditional hierarchy.

---

## 2. Certified P≠NP independence under P≠NP alone

**Status:** Conditional independence of explicit certified formulations; Paper B. Records L2278, L2286, L2294 and ROOT2063.

**Statement.** For a deterministic machine candidate e with an internally quantified unary clock degree u, let Bad_C(e,u,o) require a genuine failure receipt o: malformed code, timeout, a false NO plus a satisfying witness, or a false YES plus a sound refutation, with the relevant explicit computation record. In standard arithmetic, the sentence

> Δ_C := ∀e,u ∃o Bad_C(e,u,o)

is true exactly when P≠NP. Under P≠NP alone, Δ_C is independent of S₂¹+U_FP. Related witness-validating and lazy-machine variants remove the need for absolute UNSAT refutations by preventing false YES; their standard equivalence and independence persist. The lazy variant avoids a gratuitous time prelude.

**Meaning.** A true assertion that every proposed polynomial-time SAT solver has a demonstrable failure can escape a formal system even when the assertion's standard meaning is the familiar complexity separation.

**Proof sketch.** Assume the arithmetic proves totality of the failure-receipt relation. Eliminate the finitely many true universal-open axioms and apply Parikh bounding and Buss witnessing to obtain a fixed ordinary FP algorithm supplying receipts. Self-specialize an actual machine against the finder: on the nominated input it deliberately gives the correct opposite behavior or avoids the nominated failure mode, paying the explicit clock and code costs. The nominated receipt cannot be valid. Thus no proof yields the proposed witness finder. Standard truth under P≠NP excludes proof of ¬Δ_C. A related explicit slow-counter argument can use full receipt lengths and Parikh alone, suggesting a stronger full-T₂ formulation; that extension requires a precise compiler and bound audit.

**Significance.** High relevance to our original goal: there is no second complexity assumption in the stated result. It isolates how much more a certified failure assertion demands than a logical assertion that a solver fails.

**Novelty and caveats.** Moderate potential, but classical constructive refuter and witnessing arguments overlap. Standard equivalence is not provable equivalence in PV₁ or S₂¹. The implication Δ_C → ¬D is the relevant one-way bridge; the reverse requires represented explicit histories and remains unproved. The full-T₂ explicit-receipt extension is a candidate result, not a settled improvement to conventional P≠NP independence. Its restrictive history requirement may itself be the source of the bound.

**Primary references:** [Gutfreund–Shaltiel–Ta-Shma, hard instances](https://doi.org/10.1007/s00037-007-0235-8); [Chen–Jin–Santhanam–Williams, Constructive Separations](https://doi.org/10.46298/theoretics.24.3); [Carmosino–Grosser, Witnessing the Gap](https://eccc.weizmann.ac.il/report/2025/045/); [Oliveira, Meta-Mathematics of Computational Complexity Theory](https://arxiv.org/abs/2504.04416).

**Repository evidence:** C2273_C2280/L2278; C2281_C2288/L2286; C2289_C2296/L2294; C2057_C2064/ROOT2063. Paper B, certified counterexample statements.

---

## 3. NP versus coNP independence

**Status:** Conditional independence of a standard-equivalent explicit-certificate sentence; Paper B. Records L1918, ROOT1927, R1929 and L1934.

**Statement.** NCO asserts that there exist a verifier program e, parameter p and explicit unary degree u such that every internally unsatisfiable formula F has a genuine accepted certificate c of length at most (|F|+2)^|u|, and accepted certificates are globally sound against all represented satisfying witnesses, without a cap on soundness. In the standard model, NCO is equivalent to NP=coNP. Assuming NP≠coNP, NCO is independent of PV₁+U_FP. A fixed standard universal checker architecture can be used with an existential parameter and internally quantified degree.

Assuming ordinary one-way functions (OWF) in addition to NP≠coNP, the signed-pack construction yields independence from S₂¹+U_FP, within the stated arithmetic and native-record interfaces.

**Meaning.** The theory may admit a model in which every represented negative SAT instance has a short certificate relative to one internal degree, even when no such polynomially bounded proof system exists in the standard world.

**Proof sketch.** For the universal-open endpoint, build extensions of feasible-function models that retain old existential-open facts and progressively supply either satisfying witnesses or genuine relative refutations. Compactness and a nonstandard unary degree provide completeness while protecting global soundness. For the stronger endpoint, use uniform EUF-CMA signatures, available from OWF. For each represented roster of formulas, sample feasible witness-improvement plans, retain discovered positive assignments, and retain signatures only on unresolved rows. Discarded signatures cannot be recovered except with negligible probability because a fresh nonce is wider than all retained witness-pack information. An ordered multi-precision selection preserves all old substantial events while making every later unsafe witness-discovery event small. Packed statuses and witness lists furnish sharply bounded collection and a first-transition proof of polynomial induction, giving S₂¹. The standard model supplies the opposite truth value.

**Significance.** High potential: the stronger cryptographic model uses a familiar complexity assumption and addresses more than universal PV. The one-authority, jointly closed witness model is the principal prospective novel contribution in Paper B.

**Novelty and caveats.** The PV result has substantial Krajíček–Pudlák antecedents. The signed-pack and precision-filter construction is a stronger candidate for novelty, but still requires full independent verification of the coding, probability, and induction interfaces. Internally quantified degree is not an exterior fixed standard degree; no claim concerns conventional model-level NP=coNP with standard bounded-definition equivalences. An alternative full-T₂ result requires separate robust EF upper-window assumptions and is not part of this headline.

**Primary references:** [Krajíček–Pudlák, Propositional Provability and Models of Weak Arithmetic](https://doi.org/10.1007/3-540-52753-2_40); [Alam–Moniri, Models of Bounded Arithmetic Theories](https://doi.org/10.18778/0138-0680.2022.03); [Rompel, One-way functions and secure signatures](https://www.cs.princeton.edu/courses/archive/spr08/cos598D/Rompel.pdf).

**Repository evidence:** C1913_C1920/L1918; C1921_C1928/ROOT1927; C1929_C1936/R1929 and L1934. Paper B, signed-pack and universal-open extension arguments.

---

## 4. Proof-system completeness and simulation independence

**Status:** Conditional general theorem; unconditional concrete examples; Paper A. Record ROOT2271 and manuscript review.

**Statement.** For a fixed standard sound and complete FP refutation checker C(F,π), let

> Γ_C := ∀F [Legal(F) ∧ ¬∃w Val(F,w) → ∃π C(F,π)].

S₂¹+U_FP proves Γ_C if and only if P=NP and C is polynomially bounded. Thus P≠NP implies independence for every such checker. In full T₂+U_FP, provability implies polynomial proof-length boundedness, so NP≠coNP suffices for independence. Known superpolynomial lower bounds for C (e.g. resolution) give unconditional independence in T₂+U_FP. For proof-system simulation, provability in S₂¹+U_FP is equivalent to a uniform polynomial-time proof translation, and provability in T₂+U_FP requires polynomial proof-length simulation.

**Meaning.** Weak arithmetic cannot necessarily prove that every unsatisfiable formula has a proof in a fixed proof system, even if the proof system is complete in standard mathematics. Known proof-length lower bounds yield actual independent statements, without relying on P≠NP.

**Proof sketch.** Recast completeness as a total search for either a valid SAT assignment or an accepted UNSAT proof. Addition of true universal-open facts does not provide a counterexample witness. In S₂¹, the resulting tagged finder is polynomial-time; reading the tag decides SAT, while the proof output gives a uniform length bound. In T₂, Parikh alone gives the length bound. Conversely if P=NP and the checker is polynomially bounded, ordinary search-to-decision reductions construct the tagged finder, whose universal-open correctness can be used as an axiom. For simultaneous omissions, finite unions of sound checkers would furnish the same forbidden finder or length bound; compactness gives one internally UNSAT formula missing every fixed standard sound checker's certificate.

**Significance.** High conceptual clarity, broad theory scope and unconditional examples. The common omitted-certificate model is also a useful structural interpretation of proof-system limitations.

**Novelty and caveats.** Mainly classical consequences of Buss witnessing, Parikh bounding, Cook–Reckhow theory and known proof lower bounds. This does not prove new resolution or extended-Frege lower bounds. The common formula is internally UNSAT; a separate PV-only hull can be ambient SAT, but that stronger ambient status is not established for the S₂¹ or T₂ model.

**Primary references:** [Buss, Handbook of Proof Theory chapter](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf); [Cook–Reckhow, The Relative Efficiency of Propositional Proof Systems](https://doi.org/10.2307/2273702); [Haken, The Intractability of Resolution](https://doi.org/10.1016/0304-3975(85)90144-6).

**Repository evidence:** C2265_C2272/ROOT2271. Paper A, completeness/simulation and simultaneous missing certificates.

---

## 5. Total-search independence in randomized bounded arithmetic

**Status:** Conditional independence of an ordinary total NP search; Paper A. ROOT2023, L2342 and ROOT2343.

**Statement.** Assume the NP-machine hypothesis: some fixed nondeterministic polynomial-time machine M accepts every unary 0^m but no deterministic 2^(m^ε)-time procedure, for some ε>0, finds accepting computations infinitely often. Also assume EXP ⊄ P/poly, which follows from noncollapse of PH. For any fixed q>0 choose a fixed integer d such that dε>q. The ordinary total relation R(x,w) requiring a valid accepting computation of M on 0^(|x|^d) has a true bounded totality sentence independent of S₂¹(PV)+dWPHP(PV)+U_FP, hence of APC₁+U_FP.

**Meaning.** Even an arithmetic that supports formal probabilistic reasoning can fail to prove existence of a genuinely polynomially verifiable witness that is known to exist for every input. The decision language itself may be very easy; producing the accepting computation can be hard.

**Proof sketch.** Relative axiom elimination and Wilkie randomized witnessing turn a hypothetical proof into a randomized polynomial-time finder of valid accepting computations. Its success verifier is a Boolean circuit of density at least 1/2. Choose H∈EXP outside P/poly. For every fixed k, H has circuit complexity greater than m^k at infinitely many lengths m. Use an Umans hardness-versus-randomness generator with O(m)-bit seeds and output size m^(αk). At unary input length n choose m=floor(n^(1/j)), with j sufficiently large that the full EXP truth table and seed enumeration fit 2^{O(n^q)} time, then choose k sufficiently large to hit the finder circuit. Verify every proposed output, whether or not the guessed hardness holds. Each hard m gives a successful n=m^j, infinitely often. That contradicts the padded NP-machine hardness. Soundness excludes the negation.

**Significance.** High within total search: it uses sparse superpolynomial circuit hardness, not full almost-everywhere exponential hardness. Earlier nonzero NP p-measure results additionally give families of hard ordinary searches and strict resource hulls. This criterion identifies why an infinitely-often hitting argument suffices.

**Novelty and caveats.** Moderate potential as an explicit parameterized sparse-hardness consequence. Wilkie witnessing and Umans generators are classical; similar consequences may be implicit in the literature. The NP-machine hypothesis is stronger than P≠NP and the circuit premise remains an independent assumption. A strict chain of resource hulls is not a strict chain of axiomatic theories. This is not conventional P/NP independence.

**Primary references:** [Hitchcock–Pavan, Hardness Hypotheses](https://www.eecs.uwyo.edu/~jhitchco/papers/hhdcc.pdf); [Jeřábek, Dual Weak Pigeonhole Principle and Derandomization](https://users.math.cas.cz/~jerabek/papers/wphp.pdf); [Umans, Pseudo-random Generators for All Hardnesses](https://doi.org/10.1016/S0022-0000(03)00046-1); [Chen–Li–Oliveira–Williams, A Theory for Probabilistic Polynomial-Time Reasoning](https://arxiv.org/abs/2602.09302).

**Repository evidence:** C2017_C2024/ROOT2023; C2337_C2344/L2342 and ROOT2343. Paper A, sparse-hardness criterion.

---

## 6. Annotated deterministic P=NP independence

**Status:** Conditional independence of a standard-equivalent deterministic statement; Paper B. ROOT1951 and R1929.

**Statement.** Anno asserts that there are one deterministic machine e, an internal unary degree u and a numerical bound B such that: (i) on every legal F and every represented annotation z with |z|≤B, the machine has a genuine capped terminal history; (ii) for every F at least one allowed annotation yields a decisive YES or NO; (iii) all YES histories carry a satisfying assignment and all NO histories are globally sound. In the standard natural numbers, Anno is exactly equivalent to P=NP. Under ordinary OWF alone (which implies P≠NP),

> S₂¹ + U_FP ⊬ Anno     and     S₂¹ + U_FP ⊬ ¬Anno.

**Meaning.** In standard mathematics a bounded amount of extra information per input cannot change polynomial-time decidability: there are only finitely many possible annotations. Inside a nonstandard model, that same numerical bound may be so large that the model lacks the explicit resources to enumerate all possible annotations. The formal statement can consequently diverge from the conventional no-annotation one.

**Proof sketch.** The same signed-pack model from #3 provides a genuine positive witness or accepted negative token for every represented raw formula. A literal deterministic transducer validates an annotation: a positive witness yields YES, a valid negative signature yields NO, and all other data yield UNKNOWN. Each represented input and annotation has an actual fixed-term construction of its full computation history, whose length fits the internal degree. Choose a numerical B dominating all represented word lengths; B exists without a represented B-length string. In standard arithmetic B is constant, so one can enumerate every allowed annotation and execute the machine in polynomial time, proving equivalence to P=NP. In the model no uniform feasible list constructor supplies the necessary annotations for the constructed verifier: fresh raw contradictions require later tokens with nonces longer than any nominated explicit list bound. Standard P≠NP from OWF supplies the negative model.

**Significance.** High potential because the additional assumption is familiar, rather than a bespoke retrieval conjecture. The model is a concrete illustration that standard-equivalent formulations can have different logical strength in weak arithmetic.

**Novelty and caveats.** Strongest candidate when paired with the signed-pack theorem in #3. Its annotation-elimination obstruction is verifier-specific, not a lower bound on all SAT solvers. Neither an internal proof that Anno implies ordinary deterministic totality D nor a model-theoretic equivalence with D is established. Full same-key safety, native compilation, and induction still warrant an external proof audit; local Lean checks do not constitute an end-to-end verification.

**Primary references:** [Rompel, Secure Signatures](https://www.cs.princeton.edu/courses/archive/spr08/cos598D/Rompel.pdf); [Katz–Koo, Universal One-Way Hash Functions](https://eprint.iacr.org/2005/328.pdf); [Krajíček–Pudlák, Cryptographical Conjectures for S₂¹ and EF](https://doi.org/10.1006/inco.1997.2674).

**Repository evidence:** C1929_C1936/R1929; C1937_C1944/ROOT1943; C1945_C1952/ROOT1951. Paper B, conditional independence and annotation elimination.

---

## Appendix: terminology and verification

**PV₁:** The ordinary first-order universal theory of polynomial-time functions in the feasible-function language. A model need not contain complete computation records for every internally encoded machine.

**S₂¹:** Buss arithmetic with polynomial induction for Σ₁ᵇ formulas. Its ordinary provably total Σ₁ᵇ search witnesses are polynomial-time computable.

**T₂¹ and T₂:** T₂¹ uses stronger bounded induction and is closely related to polynomial local search. T₂ is the union of all finite T₂ⁱ theories. These levels are not all known to be strictly distinct. Full T₂ is not PA or ZFC.

**APC₁:** Jeřábek's approximate-counting framework, associated with dual weak pigeonhole principles for polynomial-time functions and randomized feasible witnessing. It is used here via S₂¹(PV)+dWPHP(PV), not a claim about every variant of randomized arithmetic.

**U_FP versus U_b:** The first adds all true universal closures of quantifier-free formulas in the fixed FP language. The latter adds true universally closed bounded formulas; it can already include a true bounded totality sentence. The two extensions must not be conflated.

**TFNP:** Total polynomially balanced NP-search relations, with witnesses verifiable in polynomial time. The assertion ∀x∃y≤t(x) R(x,y) is their bounded totality. A proof of such an assertion may produce a search algorithm or a weaker resource bound, depending on the theory.

**External versus internal degree:** A fixed exterior standard exponent k means an ordinary polynomial degree common to all model inputs. An existentially quantified internal degree u can be nonstandard; a model's represented complete computation records can satisfy such a cap while no common standard polynomial bound exists.

**Independence:** T ⊬ φ and T ⊬ ¬φ. An external complexity conjecture may be used to establish the two nonproofs. Proving that two sentences agree in the standard natural numbers does not establish equivalence inside T.

**Verification status.** The two working manuscripts include detailed proof arguments and component evidence. Eight local Lean modules were freshly replayed: 47 dependency reports, 32 axiom-free, none reporting sorryAx. These results verify local lemmas, not the full external model construction, cryptographic security reductions, Parikh or witnessing metatheorems. The sampled-signature, native compiler and proof-interface arguments require continued mathematical review before submission.

**Further work.** Prioritize (1) independent review of the entire sampled signed-pack model and annotation boundary; (2) the exact reverse implication from conventional P≠NP to a certified counterexample-totality sentence; (3) natural examples or sharper premises for the sparse-hardness TFNP result. Preserve the earlier conventional conditional theorems, but do not conflate them with these six. No public push or paper submission is authorized.

**Draft manuscripts:** Paper A, *True Universal Extensions, Total Search, and Proof-System Independence in Bounded Arithmetic*, 11 pages; Paper B, *Standard-Equivalent Formulations of Complexity-Class Equality in Bounded Arithmetic: Certified Counterexamples and Signature-Based Models*, 16 pages. Both are in the local research repository.

