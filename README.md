# Computational Complexity, Independence, and the Limits of Bounded Arithmetic

Whether P vs. NP is independent of ZFC is an open problem. In the process of exploring routes to a successful resolution, we have derived a number of independence results in weaker axiomatic systems, particularly bounded arithmetic. We also establish connections between computational complexity, bounded arithmetic, and algebraic tensor geometry.

We are sharing these results in the hope that others interested in the questions, and with perhaps more resources, will be able to use the results and tools developed to continue climbing the axiomatic hierarchy to stronger systems; it is our firm belief that P vs. NP is independent of ZFC. 

The December 25 audited baseline contains 16,378 named Lean theorem and lemma declarations across 2,226 research modules. The December 29 Paper V continuation adds the seven checked headline theorems and supporting Lean sources described below. These include supporting lemmas and alternative formulations, not 16,378 distinct research results. The manuscripts and verification ledger distinguish the kernel-checked claims from remaining paper-level arguments.

Claims of novelty and significance are deferred to the judgement of the peer review process. 

Generally speaking, the first three pre-prints concern independence using traditional techniques, while the fourth is focused specifically on exploring relationships between computational complexity and algebraic tensor geometry. The fifth extends our conditional independence results to stronger bounded arithmetic:

1. **Natural Language Lower Bounds and Trace Independence in Bounded Arithmetic**\
   *We construct a problem for which no algorithm meets a specified fixed-time bound, yet several systems of arithmetic cannot prove that lower bound. We also identify familiar computational problems whose correct evaluation cannot be established in weaker systems.*

   1. <ins>Natural non-context-freeness independence.</ins> The true statement that the unary language {0^(2ʲ) : j ≥ 0} is not context-free has three literal relational formulations independent of V⁰ and TV⁰; its specified named formulation is also independent in the explicitly formed binary polynomial-time calculus and the typed VPV presentation.
   2. <ins>Unconditional fixed-time independence.</ins> For every separately fixed positive degree s ≥ 1, an explicit native polynomial-time decision problem has fixed-time lower-bound sentences independent of V⁰, TV⁰ and the specified formed binary PV calculus with ordinary term-bounded induction.
   3. <ins>Independent SAT lower-bound bridge.</ins> For every separately fixed d ≥ 2, Θ → Lᐩ_d is unconditionally independent throughout the specified proper rational V⁰-based trace hierarchy and its union, where Θ is the negation of the conventional total-decision SAT sentence and Lᐩ_d is the literal fixed-degree positive SAT-search trace lower bound. Under P ≠ NP, Lᐩ_d itself is independent there. This is not unrestricted independence of P vs. NP.

2. **Conditional Independence of Conventional SAT Decision**\
   *We identify additional, precise conditions under which even fairly powerful bounded-arithmetic systems cannot settle P vs. NP. We also isolate a remaining obstacle to eliminating those conditions.*

   1. <ins>Conditional conventional SAT independence.</ins> If P ≠ NP and either the partial-count condition (PCM) or the infinitely-often unary-search condition (IO-US) holds, then the specified conventional polynomial-time SAT total-decision sentence is independent of the verified binary PV₁ and TV⁰ presentations. The ordinary mathematical meaning of that sentence is exactly P = NP.
   2. <ins>Hard-anchor theorem.</ins> P ≠ NP alone implies the existence of a genuine nonstandard SAT instance that is satisfiable in the ambient model but lacks a represented satisfying assignment in its polynomial-time hull.
   3. <ins>Degree-preserving cone compression.</ins> A nonempty countable family of internally negative formulas in a canonical finite-parameter hull can be compressed into one new common negative anchor while preserving the entire projected old ultrafilter, every old negative formula, and every old reduction and nonreduction. This does not settle cofinality over newly generated terms.

3. **Native Trace-Resource Hierarchies in Weak Bounded Arithmetic**\
   *We construct infinitely many distinct axiomatic systems between familiar levels of arithmetic, measure exactly how particular computational resources change their power, and construct uncountably many theories with identical individual resource profiles but different deductive strengths.*

   1. <ins>Prime-indexed dense hierarchies.</ins> For every prime p, an explicitly constructed countably infinite, strictly ordered dense chain of theories runs from V⁰ to TV⁰, with modular computation at its characteristic anchor. These are specified chains, not a classification of all intermediate theories.
   2. <ins>Continuum-many distinct theories with matching resource profiles.</ins> There are continuum-many deductively distinct theories in the constructed families that agree on their individual resource limits. Thus those computational-power coordinates do not uniquely determine deductive strength.
   3. <ins>Exact deductive lattice structure.</ins> Actual intersections of theories can prove disjunctive statements that the coordinatewise resource minimum cannot. We characterize finite and compact-family orders and their effective axiomatizability, including exact computability-degree results for the specified Cantor families.

4. **Tensor Geometry, Computational Complexity and Independence**\
   *We show that remarkably simple geometric constraints can force exponentially large exact solutions, that even polynomial-size solutions can exist beyond the proving power of certain mathematical systems, and that compressing geometric representations can introduce substantial computational difficulties of its own. Together, these results establish a bridge between algebraic tensor geometry, computational complexity, and the fundamental limits of mathematical reasoning.*

   1. <ins>Sharp two-local versus three-local boundary for geometric solutions.</ins> Every matched system of unary and bilinear homogeneous constraints on projective-line factors over 𝔽_q has a simultaneous point over 𝔽_(q²), and the extension-degree bound of 2 is sharp. In contrast, for every N ≥ 1, we construct a matched three-local family over 𝔽₅ on 2N projective-line factors with exactly 2ᴺ transverse geometric points, each of minimal field-extension degree 2ᴺ. Thus permitting a third factor per constraint can force exponentially greater extension degree.
   2. <ins>Representation-dependent independence of geometric certificates.</ins> For the same matched three-local family over 𝔽₅, the existence of a compact symbolic tower descriptor is provable in V⁰ and hence TV⁰, while the existence of a complete flat field certificate is independent of both. At the same nonstandard input in the same canonical cut model, the compact descriptor is represented but no flat certificate exists. This establishes a rigorous difference in provability between two precise representations of the same geometric problem, not independence of all possible formulations.
   3. <ins>Independence of polynomial-size rank-one tensor certificates.</ins> For any two distinct primes p and q, we construct an explicit rank-one matrix existence statement encoding opposite-prime modular computation that is standard-true but independent of V⁰ augmented by every fixed positive p-power modular-prefix axiom. The witnesses themselves have polynomial size. Both the literal open formula and its universal closure are kernel-checked, in the specified fixed-power modular-prefix and rank-only schemes.
   4. <ins>Compact geometric descriptions do not guarantee efficient computation.</ins> Even testing whether one coefficient of an element in an explicitly specified compact extension tower is nonzero is ModₚP-complete in the ordinary complexity-theoretic proof. Uniformly across small primes, exact retrieval is #P-hard under polynomial-time Turing reductions; efficient general retrieval would imply P = NP. Lean checks the complete exact count-preserving native-verifier-to-geometric-query construction, the polynomial measured bit-pass emitter, and the field-oracle/CRT protocol. The full physical single-tape implementation remains a separate premise of the native complexity-class corollary; the ordinary complexity-theoretic statement is not asserted as unconditional native class completeness in Lean.
   5. <ins>Algebraic complexity can change between models of arithmetic.</ins> We construct an explicit efficiently computable binary sequence with infinite Hankel rank in standard mathematics, but whose literal unary- and binary-index stationary matrix representation sentences hold in a nonstandard model of V⁰ and TV⁰. The corresponding independence is kernel-checked for the precise literal statements; no PV₁ extension is claimed. A proposed change of formal-series relation ideal to that of a translated elliptic curve, u² + u = z³ over 𝔽₂, remains unfinished research, not an established result.

5. **Conditional Independence and Unprovability of P vs. NP in Bounded Arithmetic**\
   *We prove four conditional independence theorems and three one-sided unprovability results for the specified native SAT decision sentence, whose standard meaning is exactly P = NP.*

   1. <ins>Weak hierarchy independence.</ins> Under PCM or IO-US, both polarities are unprovable throughout the specified proper weak trace-theory families, without assuming P ≠ NP.
   2. <ins>Stronger arithmetic independence.</ins> Under P ≠ NP and the respective explicit extra hypotheses, independence holds in the verified PV₁, S₂¹ and full T₂ presentations, including their specified true-axiom extensions.
   3. <ins>One-sided unprovability.</ins> Under the respective extra hypotheses, P ≠ NP is unprovable in PV₁, S₂¹ and T₂ without assuming P ≠ NP itself. All seven headline implications have kernel-checked Lean proofs; the external hypotheses remain unproved. See the manuscript and [final acceptance audit](research/atg/continuation/C2465_C2472/X2472/NOTE.md).

**Potential future work:**

1. We identified a Pareto frontier within our constructed resource hierarchy under an explicitly imposed resource-budget constraint. Explore whether an intrinsic tradeoff exists beyond this illustrative constraint. In particular, investigate whether there is an inherent conservation relationship at play. Identify whether there are relationships between this and the No Free Lunch Theorem.
2. Develop tensor and algebraic-geometric problems whose solutions are polynomial-size but whose existence cannot be proved in increasingly powerful theories, ideally reaching PV₁.
3. Find a way to derive the necessary compatibility or cofinality conditions from P ≠ NP alone. Demonstrate that, if P ≠ NP, it is independent of PV₁.
4. Demonstrate that P vs. NP is independent of PA and ZFC. 
5. [Extra credit] Determine the relationship, if any, between Hilbert’s 10th, Chaitin information measures, and the independence of P vs. NP. 
6. [Extra credit] An infinite number of problems in P are not tractable, and non-deterministic machines are not physically realizable, yet the notions are in practice highly useful. Why? Are there other definitions of P vs. NP that are more fundamental? Can we define non-deterministic class separation in terms of a continuous boundary specifying the minimum number of externally supplied bits needed to recover a valid witness? Can we characterize families where each additional bit reduces the necessary computational work by a predictable amount? After all, something cannot come from nothing. 

AI disclosure: Yes. 


---

## Repository and verification status (25 December 2026)

The description above has been aligned with the scope of the latest checked manuscripts. For exact theorem scope, the audited declaration count, and outstanding proof bridges, please read [VERIFICATION_STATUS.md](VERIFICATION_STATUS.md). The [replication instructions](REPRODUCING.md) describe the pinned Lean verification and PDF rebuild process.

### Five preprints

- Paper I: Natural Language Lower Bounds and Trace Independence: [PDF](papers/PAPER_I_Trace_Independence_Rev1079_Expanded_Diagrams.pdf) | [TeX](papers/PAPER_I_Trace_Independence_Rev1079_Expanded_Diagrams.tex)
- Paper II: Conditional Independence of Conventional SAT Decision: [PDF](papers/PAPER_II_Conditional_SAT_Independence_Rev1079_Expanded_Diagrams.pdf) | [TeX](papers/PAPER_II_Conditional_SAT_Independence_Rev1079_Expanded_Diagrams.tex)
- Paper III: Native Trace-Resource Hierarchies: [PDF](papers/PAPER_III_Trace_Resource_Hierarchies_Rev1080_Pareto_Diagram.pdf) | [TeX](papers/PAPER_III_Trace_Resource_Hierarchies_Rev1080_Pareto_Diagram.tex)
- Paper IV: Tensor Geometry, Computational Complexity and Independence: [PDF](papers/PAPER_IV_Tensor_Geometry_Rev1093_Expanded_Diagrams.pdf) | [TeX](papers/PAPER_IV_Tensor_Geometry_Rev1093_Expanded_Diagrams.tex)
- Paper V: Conditional Independence and Unprovability of P vs. NP in Bounded Arithmetic: [PDF](papers/PAPER_V_Conditional_Independence_and_Unprovability.pdf) | [TeX](papers/PAPER_V_Conditional_Independence_and_Unprovability.tex) | [Lean acceptance](research/atg/continuation/C2465_C2472/ROOT2471/SevenAccepted2471.lean)
