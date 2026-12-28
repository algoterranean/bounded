---
title: "Research Roadmap: Geometric Independence and Information in Bounded Arithmetic"
subtitle: "Assessment of the six follow-up questions in the bounded repository"
date: "25 December 2026"
geometry: margin=0.85in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
toc: true
toc-depth: 2
---

# Executive summary

This roadmap records proposed follow-up work after the four preprints in the [bounded repository](https://github.com/algoterranean/bounded), frozen at the audited Cycle 1093 baseline. These are research directions, not claims that the proposed theorems have already been proved or verified in Lean. The most promising immediate objective is to develop *natural geometric total-search principles* with explicit polynomial-size witnesses, identify the weakest arithmetic theories proving their totality, and establish conditional unprovability in stronger theories including PV$_1$. A complementary longer-term programme relates external witness information to computational work and to deductive information hidden in the dense resource hierarchy.

| README topic | Feasibility of intermediate results | Potential significance |
|:--|:--|:--|
| 1. Intrinsic resource frontier | High for information bounds; uncertain for mixed-prime cost | Moderate to high |
| 2. Geometric independence | High for conditional SIS and local-search bridges | High; direct ATG contribution |
| 3. Conventional SAT independence | High for reformulations; low/uncertain for full endpoint | Very high |
| 4. PA and ZFC | Low for full endpoint | Exceptional, but long-term |
| 5. Diophantine and Chaitin connections | High for internal representation bridges | High if exact theory classification |
| 6. Witness-information continuum | High for controlled models; uncertain for explicit SAT | High for genuine geometric bounds |

# 1. Intrinsic Pareto tradeoffs

Paper III's exact two-coordinate construction permits both coordinates to increase under theory joins. A universal zero-sum conservation principle for provability is therefore not justified. The proposed frontier under a unit-sum budget is a restricted frontier, not evidence for an intrinsic cost.

A more rigorous consequence of the fixed-profile family is a deductive-information bound. Take a finite subfamily with $2^n$ theories sharing the same individual resource profile and independently selectable theorem-membership probes $C_1,\dots,C_n$. Given access only to a binary theoremhood oracle, a deterministic decision tree of depth $q$ distinguishes at most $2^q$ theories. Uniform selection therefore gives the exact-recovery bound
$$\Pr[\text{correct identification}]\leq \min(1,2^{q-n}).$$
Randomized query strategies obey the same bound by fixing their random coins. The $n$ named probes achieve the worst-case bound of $n$ queries. More generally, allowing Hamming error $r$ gives a bound of $\min(1,2^{q-n}\sum_{j=0}^r\binom nj)$.

A finite fixed-weight selection family also allows a description-complexity comparison: condition on the number of positive probes to recover the selection from an effective theorem enumerator without deciding arbitrary nonmembership. In the uniformly computably enumerable finite subfamily, enumeration description length and the finite selection's prefix complexity agree up to constant overhead with these parameters. These bounds quantify the information defining a theory that its individual resource coordinates do not disclose. They do not say that adding an axiom destroys theorems.

**Further work.** Formalize the finite probe construction and query bounds; determine whether mixed-prime resources generate genuine computational synergy; define a cost independently of the desired frontier (for example, resource acquisition or proof length) and derive upper and lower bounds for the same cost. A substantive mixed-prime interaction theorem would be more novel than a counting corollary.

Prior research: [Wolpert and Macready, No Free Lunch Theorems for Optimization (1997)](https://doi.org/10.1109/4235.585893); [Smolensky, Algebraic Methods in Boolean Circuit Complexity (1987)](https://doi.org/10.1145/28395.28404); [Williams, Nonuniform ACC Circuit Lower Bounds (2014)](https://doi.org/10.1145/2559903). No Free Lunch depends on averaging conditions over optimization problems; it is not automatically a statement about extensions of formal theories.

# 2. Geometric existence and independence reaching PV$_1$

## Short rank-one kernel points

For $A\in\mathbb F_q^{n\times m}$, with $q>2$ prime and $2^m>q^n$, the map $x\mapsto Ax$ on Boolean inputs must have a collision. Hence
$$\exists z\in\{-1,0,1\}^{m}\setminus\{0\}:\quad Az=0.$$
A standard-true total search task is to find such a vector. Use auxiliary variables $t_i=z_i^2$, $t_i z_i=z_i$, and $\sum_i z_i u_i=1$; the latter certifies nonzero over a field. Pin a chart $v_0=1$, concatenate $v=(1,z,t,u)$ and encode all quadratic monomials as entries of $W=vv^\mathsf{T}$. Normalization requires $W_{00}=1$ and $W_{ij}=W_{i0}W_{0j}$. The resulting solution size and extraction cost are polynomial in the explicit input size.

Under a suitable growing-prime Short Integer Solution (SIS) hardness assumption, a PV$_1$ proof of the totality of this precisely encoded task would, by witnessing, yield an efficient SIS solver. This gives a candidate *conditional* independence theorem, not independence under P $\ne$ NP alone. The more significant remaining objective is to identify positive provability in a named stronger theory and characterize the precise collision principle needed.

Sources: [Ajtai, Generating Hard Instances of Lattice Problems (1996)](https://eccc.weizmann.ac.il/report/1996/007/); [Gentry, Peikert and Vaikuntanathan (2008)](https://doi.org/10.1145/1374376.1374407); [PPP-Completeness with Connections to Cryptography](https://arxiv.org/abs/1808.06407).

## Geometric polynomial local search

Paper IV's normalized rank-one LOC certificate translation supplies much of a second route. Define a single uniform total relation on well-formed acyclic circuit descriptions with polynomial bounds and a checkable fallback on malformed descriptions. Encode a local-optimum certificate as a sparse rank-one witness, with uniform polynomial-time construction and witness extraction. The target is
$$\mathsf{PLS}\not\subseteq\mathsf{FP}\quad\Longrightarrow\quad
\mathsf{PV}_1\nvdash\mathrm{RankLOC},\qquad
T^1_2\vdash\mathrm{RankLOC}.$$
The second implication is a separate positive proof target, requiring formalization of uniform construction and totality *inside* the theory. External polynomial reducibility alone does not establish internal provability. Suitable cryptographic hardness assumptions for a subclass of PLS provide a separate conditional route.

Sources: [Buss and Krajíček, PLS and bounded arithmetic](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Si2Ti2sep/index.html); [Lombardi et al., PPAD is as Hard as LWE and Iterated Squaring (2022)](https://eprint.iacr.org/2022/1272.pdf).

## Natural multihomogeneous systems and product tensors

[Aldi, Gharibian and Rudolph, An Unholy Trinity: TFNP, Polynomial Systems, and the Quantum Satisfiability Problem (ITCS 2026)](https://doi.org/10.4230/LIPIcs.ITCS.2026.7) provides a natural geometric starting point: satisfiability guarantees derived from multihomogeneous Bézout theory and approximate rank-one product-state solutions. Investigate a polynomial-size dyadic coordinate representation with explicit residual and tolerance accounting, legal incidence/representative certificates, exact polynomial-time verification, and a uniform malformed-instance fallback. Establish which theories prove this totality, and whether its bounded-arithmetic strength is characterized by a known total-search class. Do not claim hardness of MHS, or an unconditional separation, without separate proof.

**Priority:** short-kernel and LOC classifications first, then multihomogeneous natural geometry. Start with proof-ready formulations, internal bounded reasoning, witnessed reductions and independent novelty review. Avoid gratuitous geometric reformulations of arbitrary circuits.

# 3. Conventional SAT independence in PV$_1$

Paper II's target is the conventional terminal decision sentence, including both terminal polarities, rather than a positive-only search surrogate. The existing hard-anchor theorem follows from P $\ne$ NP, but the PCM or IO-US hypothesis supplies additional compatibility. The recursive oracle construction obstructs a relativizing derivation of either condition from P $\ne$ NP alone.

IO-US is connected to absence of immune NE witness relations against deterministic E-time search, via unary padding and witness-preserving Cook--Levin reductions. See [Allender, Time-Bounded Kolmogorov Complexity in Complexity Theory](https://people.cs.rutgers.edu/~allender/papers/chapter.pdf). A candidate reformulation of PCM uses
$$C_k(S)=\{m\in S: \exists a\ V(g(1^m),a)\ \land\ Kt(a)\le k\lceil\log_2(m+2)\rceil\}.$$
A fixed $k$ permits polynomially bounded enumeration of descriptions and simulation; conversely a clocked polynomial routine has outputs of $Kt$ complexity $O(\log m)$. PCM then asks for either an infinite low-information success set or a suitable infinite P-decidable subneighborhood with computably bounded finite counts. A partial count modulus can be totalized by hardwiring one known success into each routine (if no success exists use the zero bound). This does not bound the last successful index. These are paper-level lemma candidates requiring an audit.

The direct model-theoretic route is more promising than trying to derive IO-US globally. Cone compression preserves the old family of negative instances, but creates new terms depending on the packed parameter. Prove self-localization for stable slots, padding, conjunctions with protected negative keys, and selector subdisjunctions before tackling arbitrary terms. The goal is a single protected lower negative anchor cofinal over newly generated negatives, while preserving one fixed genuine terminal machine and both terminal polarities. A complementary possibility is adapting Herbrand-saturated polynomial-time ultrapowers to this invariant.

Sources: [Bydžovský and Müller, bounded arithmetic and circuit lower bounds](https://doi.org/10.1007/s00153-019-00681-y); [Oliveira, Meta-Mathematics of Computational Complexity Theory](https://arxiv.org/abs/2504.04416); [Sazonov's positive-search formalization](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/BoundedArithmetic/Sazonov.html). Do not conflate provable correctness of any particular named standard solver with provability of the existential conventional terminal decision sentence.

# 4. PA and ZFC

The conventional existential polynomial-time SAT decision sentence is arithmetically $\Sigma_2$, using a decidable clocked correctness predicate. Its negation is $\Pi_2$. Under standard truth of P $\ne$ NP, proving unprovability of that lower-bound sentence in a sound theory would give independence. A nonstandard model satisfying P=NP must use nonstandard parameters for a purported solver, since each genuinely standard clocked solver has a finite standard counterexample under the hypothesis.

PA proves totality of arbitrary finite computation traces and exhaustive bounded searches; missing-output mechanisms in weak theories cannot be carried over directly. Ben-David and Halevi show that failure to prove P $\ne$ NP even in PA plus all true $\Pi_1$ statements implies exceptionally near-polynomial deterministic SAT algorithms. This is not a consequence of ordinary PA nonproof alone, but it is a serious restriction on methods preserving all true universal facts.

**Milestones.** Isolate exactly which induction or collection axioms defeat existing constructions; investigate progressively stronger bounded and induction fragments; establish relative consistency of the conventional P=NP sentence with each $I\Sigma_n$ to obtain consistency with PA by compactness; seek a distinct relative-consistency argument for ZFC. Arithmetic truth is not changed by ordinary forcing of an omega-standard model. Oracle separations are no substitute for formal independence.

Sources: [Ben-David and Halevi, On the Independence of P versus NP (1992)](https://janos.cs.technion.ac.il/COURSES/238900-13/Papers/Ben-David-Halevi.pdf); [Aaronson, Is P Versus NP Formally Independent? (2003)](https://scottaaronson.com/papers/indep.pdf); [DeMillo and Lipton (1980)](https://doi.org/10.1145/800141.804652); [Baker, Gill and Solovay (1975)](https://doi.org/10.1137/0204037).

# 5. Hilbert's tenth problem and Chaitin information

There is substantial prior work directly linking bounded Diophantine representations with arithmetic strength: [Pollett, On the Bounded Version of Hilbert's Tenth Problem (2003)](https://www.cs.sjsu.edu/faculty/pollett/papers/hilbert10.pdf).

For genuine formulation robustness, encode SAT and its native execution/certificate checks using Boolean constraints. For example, AND is $z=xy$, NOT is $z=1-x$, and Booleanity is $x(x-1)=0$. Sum-of-squares combination of residuals over the integers gives a single degree-four polynomial of input-dependent size. Prove both directions of witness-preserving equivalence *inside* the target theories, including explicit polynomial bit bounds. This is not the same as a fixed universal polynomial with fixed number of variables and a short witness, nor the unbounded MRDP theorem.

The stronger target is to classify bounded Diophantine principles or MRDP representation across the prime-indexed trace hierarchy. Identify the precise compression/representation rules needed in the existing formalisms. A recent [unreviewed preprint](https://hexagonmath.org/2612.01309v1) claims related advances; verify its proofs independently before relying on them.

For Chaitin, an ordinary conditional Kolmogorov description of a canonical satisfying assignment given its formula can have constant length: run exhaustive search until the first satisfying assignment. The meaningful measure of computational accessibility is time-bounded description complexity, not information content in isolation. This links questions 1, 3 and 6; no direct implication from Chaitin incompleteness or Hilbert's tenth problem to conventional P vs. NP independence has been established.

Sources: [Matiyasevich (1971)](https://doi.org/10.1070/IM1971v005n01ABEH001004); [Manders and Adleman, NP-Complete Decision Problems for Binary Quadratics (1978)](https://doi.org/10.1016/0022-0000(78)90044-2); [Chaitin, Information-Theoretic Limitations of Formal Systems (1974)](https://doi.org/10.1145/321832.321839); [formalization of Hilbert's tenth problem in Coq](https://lmcs.episciences.org/9153).

# 6. Witness information and computational work

For a polynomially verifiable relation $R(x,w)$ and a fixed uniform clocked decoder $D$, define
$$H_D(x,T)=\min\{|h|:D(x,h)\text{ produces an }R\text{-valid witness within }T\text{ steps}\}.$$
For worst-case profiles use positive inputs of length $n$; fix the decoder uniformly across lengths, and distinguish instance-dependent hints from nonuniform length advice. Account separately for the cost of generating a hint.

Enumeration over exactly $b$ supplied bits gives
$$T_{\mathrm{det}}(n)\ \le\ 2^b(T(n)+\operatorname{poly}(n))$$
up to uniform simulation/verification overhead. Logarithmically many hint bits with polynomial-time recovery still yield deterministic polynomial-time search. Polynomially many hint bits with polynomial-time verification encompass NP. P=NP iff every polynomially bounded, polynomially verifiable NP search relation has uniform polynomial-time zero-hint recovery on positive inputs.

An exact model calibrates the intuition: for unstructured oracle search over $N$ possible positions containing one marked answer, with an arbitrary $b$-bit hint, each hint's all-negative branch can identify at most $q+1$ targets after $q$ queries, if the last target may be inferred. Thus $N\le 2^b(q+1)$. Partitioning the targets into balanced buckets and using the hint as a bucket index attains
$$Q(N,b)=\left\lceil\frac{N}{2^b}\right\rceil-1.$$
This is an unconditional oracle-model result, not an explicit SAT lower bound. It explains a precise sense in which each added bit approximately halves work; other structured families have different profiles. For example, a large affine solution space can have zero required hint bits because Gaussian elimination is efficient.

**Research milestones.** Establish transport inequalities under witness-preserving reductions (two-way reductions are needed for equivalence); compute profiles for bounded-width tensor networks and explicitly supplied factorization versus factor acquisition; distinguish intrinsic geometry from representation artifacts. Avoid assuming ETH in light of recent claimed results; state each hardness premise explicitly. The familiar polynomial-time definition is valuable because it is machine-robust and closed under composition, not because every polynomial algorithm is practical. NP uses an existentially quantified certificate with a deterministic verifier, not a physically realized nondeterministic machine.

Prior art: [Kintala and Fischer (1980)](https://doi.org/10.1137/0209003); [Vafa, Chen and Hirahara, compressible witnesses (2021), §10](https://eccc.weizmann.ac.il/report/2021/166/download/#page=47); [Salamon and Wehar, Effective Guessing Has Unlikely Consequences (2023)](https://doi.org/10.1007/s00224-023-10119-x); [Antunes et al., Low-Depth Witnesses](https://lance.fortnow.com/papers/files/witness.pdf); [Nondeterministic Kolmogorov complexity (CCC 2026)](https://doi.org/10.4230/LIPIcs.CCC.2026.9).

# Recommended work programme

Organize the six directions into three coordinated tracks rather than six unrelated projects.

1. **Geometric independence (2 + 5):** define exact total short-kernel and local-search principles, prove the standard mathematical reductions, establish upper provability and conditional lower provability, test and formalize, then tackle genuinely natural product-tensor geometry and Diophantine representation.
2. **Information and deductive strength (1 + 6):** formalize finite fixed-profile theory reconstruction; derive exact witness-information profiles and geometric bounds; seek an intrinsic resource-cost theorem. Potential fifth-paper theme.
3. **Stronger arithmetic (3 + 4):** formalize the information-theoretic compatibility reformulation, close the new-term cofinality gap, and isolate the induction barrier before aspiring to PA/ZFC.

The initial research loop will pursue track 1. Each candidate theorem must specify the exact sentence, input sizes, witness bounds, interpretation/encoding, internal versus external equivalence, theory and hypotheses. Report proof status separately from Python experiments and kernel-checked Lean theorems. A result is not publication-ready merely because it is conditional or formalized: compare its exact claims with primary literature and subject the proof to independent audit.
