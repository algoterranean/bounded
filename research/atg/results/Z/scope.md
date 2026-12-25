# Z · What survives a change of theory or verifier?

## Claims and negations

For a sentence A write Ind(S,A) for S ⊬ A and S ⊬ ¬A. Its negation is that **some finite S-proof concludes A or ¬A**. Use classical first-order PA and ZFC, with arithmetic interpreted on ω in ZFC. For each T in {PA,ZFC} fix the formulas below before considering proofs.

* **Z1-H.** Con(T) implies Ind(T, H_M ∉ P), for M = M_T. The assertion inside T negates ∃e,d≥1 [e decides H_M on every x by (|x|+2)^d steps], with e ranging over all valid codes (only d has the positivity constraint). A counterexample would be a consistent listed T with a proof of either side.
* **Z1-V.** Put S = T + Δ where Δ denies a polynomial-clock decision program for v1 SAT, an explicit choice of the P ≠ NP axiom. Con(S) implies Ind(S,L₂ᵍ) and hence Ind(T,L₂ᵍ), using M_S for **both** conclusions. Here L₂ᵍ = ∀e ∃y W₂ᵍ(e,y), with negation ∃e ∀y ¬W₂ᵍ(e,y). Falsification requires Con(S) and a proof of one side in S. This is a changed verifier. Neither calibration asserts independence of ordinary SAT.
* **Z2.** Ind(T,L₂) and Ind(T,Δ) for ordinary v1 remain open. A proof in T of the relevant sentence or its negation would refute the corresponding goal. For each explicitly coded natural target Ψ below the weaker bridge is U ⊢ Ψ → L₂. Its semantic failure would require a model of U + Ψ + ∃c C₂(c).

These are mathematical derivations for review. No proof assistant or stored PA/ZFC derivation is claimed. See [claims and costs](claims.md), [delta](delta.md) and [baseline pp. 14–16](../../baseline/Track_A/Geometry_and_Independence_Research_Plan.pdf#page=14).

## A proof checker and an exact gate

Use shortlex rank 2^length − 1 + unsigned value for words, preserving leading zeros. Code a finite list by concatenating blocks 1^m 0 w with w of length m, then ranking the word. Noncanonical parses fail. Use prefix trees coded as lists with consecutive constructor tags starting at zero in this order — variable with numerical index, zero, successor, plus, times, equality, membership, negation, implication, universal binder with index. Use the appropriate sublanguage. Expand abbreviations and derived connectives before coding. Use numeral substitution in PA. In ZFC substitute by existentially binding the free variable to the unique finite ordinal specified by the numeral, expanding ordinal zero and successor by their set definitions. Always use the least fresh indices.

For B = T or S, Prf_B(p,z) tests a nonempty list of triples (formula, rule, data) ending in z. Use the following Hilbert checker, starting at rule zero in the order given.

1. A propositional tautology, checked by truth table with maximal nonpropositional subformulas as atoms.
2. Universal instantiation with a recorded free-for-substitution term.
3. ∀x(A → D) → (A → ∀x D), x not free in A.
4. Reflexivity or equality substitution s=t → (A[s/x] → A[t/x]), with both substitutions admissible.
5. A theory axiom. Match PA successor injectivity, zero exclusion, the addition and multiplication recursions and full induction with parameters. For ZFC match extensionality, empty set, pairing, union, power set, infinity, foundation, choice by well-ordering, separation and replacement with parameters. Include Δ literally for S. Use universal closures, allowing bound variable renaming. Supply schema formula and parameters as data and reconstruct the instance.
6. Modus ponens from two earlier indices.
7. Generalization from an earlier line with a variable index.

Rule data give all displayed substitutions and line references. Reject ill-formed syntax and wrong tags. There are no open hypotheses. All parsing, comparison, bounded truth tables and reconstruction are primitive recursive (PR). Graphs of fixed PR definitions are eliminable abbreviations in B. For recursion, a coded list of earlier values witnesses the graph, and induction proves existence by appending one entry and uniqueness by comparing entries. Composition uses existential intermediate values. This also proves each concrete closed checker computation in B. The syntax concerns the expanded base language, avoiding a checker that must recognize axioms for itself.

Let diag(i) return the code obtained by substituting i into the sole free variable of formula i, with a fixed default on malformed input. Write neg for prefixing negation. Take the actual formula

    D(v) ≡ ∀p [Prf_B(p,diag(v)) → ∃q≤p Prf_B(q,neg(diag(v)))].
    b = code(D),    r = diag(b),    ρ_B = sentence coded by r.
    Bad_B(p) ≡ Prf_B(p,r) ∧ ∀q≤p ¬Prf_B(q,neg(r)).

Since B verifies diag(b)=r, B proves ρ_B ↔ ∀p ¬Bad_B(p). Under Con(B), a standard proof p of ρ_B would have no opposite proof up through p. Checking those finitely many numerals in B gives ¬ρ_B. Conversely a standard proof q of ¬ρ_B excludes each proof of ρ_B below q by consistency. B checks this finite initial segment and uses the single verified q for **all** p≥q. Thus B proves ρ_B. Both cases contradict consistency. This is the [Rosser argument, 1936, pp. 87–91](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/extensions-of-some-theorems-of-godel-and-church/0461E34DC1F219C459EE84CC2FA89068). In particular no standard p satisfies Bad_B. No reflection axiom or ω-consistency is used.

**Machine index.** Use a counter program with unary registers initially zero, instruction tags 0 (increment and jump), 1 (jump if zero, otherwise decrement and jump), 2 (halt). Its index is the list code of instruction tuples. The following constructor specifies the index symbolically, without a decimal expansion. Let C(f) denote compilation of a fixed PR definition into fresh registers, preserving inputs. Use zero by clearing, projection by copying through a temporary then restoring, successor by copying and incrementing, composition left to right, recursion by copying the recursion argument to a countdown and accumulating successive values from the base with an ascending index. Each loop tests and decrements before its body. Allocate temporaries in order, clear scratch on exit, and implement unconditional jumps by testing a reserved zero. Labels denote offsets from instruction zero. Use the fixed checker above for Bad, with bounded tests in increasing index order. In this notation the index is

    M_B = code([loop: C(Bad_B)(p → a), testdec(a,advance,stop),
                advance: inc(p,loop), stop: halt]).

The PR source and compilation convention specify a family of indices if equivalent low-level parser implementations are used. Choose one expansion once. **All occurrences of the gate refer to that same index.** A numeric binary or decimal instruction dump has not been generated. A tick executes one instruction including halt. After halt the configuration is absorbing. Set G_B(n) to one iff no halt instruction has executed after exactly n ticks, with G_B(0)=1. In n ticks all counters are ≤ n, so n ticks of this fixed program cost O((n+1)²) by direct unary scans. This is an external check.

B proves the compiler invariant by induction on each fixed PR definition with induction on the recursion argument in the recursion case. Hence each completed iteration tests its own p correctly. Induction on p proves that if all earlier tests fail, iteration p is reached in some finite time. Induction on the trace gives the converse, since a halt can occur only after a positive test. Thus B proves

    ρ_B ↔ ∀n G_B(n)=1.

Counting p as a tick would be an unjustified complexity bound. Only the elementary instructions above count.

## Z1-H · A hierarchy instance provable in T

Use the v1 transition tables as ordinary decision machines with accept/reject and ignored output, allowing arbitrary polynomial deadlines. Let H on x = 1^m 0 e 0^j, |e|=m, valid e, be the complement of acceptance by e on x within 2^|x| transitions. Reject other inputs. This is an explicit specialization of [Arora–Barak, draft §3.1, Theorem 3.1](https://theory.cs.princeton.edu/complexity/book.pdf?trk=public_post_comment-text#page=82). The internal argument follows.

For n=|x| a scan of the table and marked tape contents costs polynomial time in n+2^n per simulated transition, hence total time 2^O(n+1). Successive configurations and the clock are PR. Induction on the step number verifies the scan simulation since each head visits at most one new cell per step. For any candidate (e,d) choose k=4(d+|e|+2), n=2^k and j=n−2|e|−1. For k≥4, induction gives 2^k≥k² and d(k+1)<k². Thus (n+2)^d ≤ 2^((k+1)d) < 2^n. On the padded word the decision and its complement would agree. All inequalities and list constructions use PA induction, including for internally quantified d. Hence T proves H ∈ EXP and H ∉ P.

Set H_M(x)=H(x) ∧ G_T(|x|). In T, nonhalting gives H_M=H. A first halt h implies that H_M is empty at all lengths ≥h. A table of bits below h exists by recursion on the first 2^h−1 shortlex ranks, appending the PR test result. A finite binary tree stores these bits, reading one input symbol per transition and deciding at the right sentinel or rejecting on reaching depth h. Its running time is ≤ n+2. This proves H_M ∈ P in that branch even when h is internally nonstandard. Consequently T proves (H_M ∉ P) ↔ ρ_T, and both nonprovability directions follow separately from Rosser.

## Z1-V · Matched SAT control

Write Vᵍ(F,a)=V(F,a) ∧ G_S(|F|). In both the input and accepted-output tests use Vᵍ. Leave the pair grammar, invalid-code rule and inclusive deadline unchanged. Then B = S proves W₂ᵍ(e,y) ↔ W₂(e,y) ∧ G_S(|F|) for parsed pairs, rejecting malformed pairs on both sides. The bit string 0 still witnesses invalid e. No failure is required to hit a planted formula.

In S the nonhalting branch gives L₂ᵍ = L₂. A perfect c would make S₂(c,F) a polynomial-time decision predicate, contradicting Δ by the decision bridge below. For the first halt h, only n<h matters. For each of the first 2^h−1 words form a record containing a success flag and the least valid assignment if one exists, using the finite range of assignments through the maximum named index (≤ n). Malformed inputs and unsatisfiable words get the reject flag. This is bounded finite comprehension by recursion, with no feasible construction time assumed.

Build a single table as follows. State zero moves off the left sentinel into the root. A prefix p of length <h has state 1+rank(p). A read bit moves right to its child or rejects if it reaches depth h. At the right sentinel reject on a negative flag, accept immediately for an empty witness, or emit the first bit and enter a private suffix chain, accepting on the last emission. Keep both work heads fixed, preserve symbols, and fill unreachable rows by rejection. Number extra states by the prefix sums of max(0,ℓ−1), where ℓ is the stored answer length. Thus q ≤ 1+(2^h−1)(h+1). Serialize every one of the 36q rows with the v1 field widths. Construction is PR in h, including the actual code word of length q+1+36q(⌈log₂(q+2)⌉+12). PA proves existence by successive list concatenations, proves prefix-state correctness by induction on consumed bits and suffix correctness by induction on emitted bits. These are uniform internal proofs for all h, with no external enumeration of a nonstandard set.

On every gated yes-instance the elapsed steps are n+1+max(1,ℓ) ≤ (n+2)², including the halting emission. At n=0 this is two steps. Hence S proves ∃e ∀y ¬W₂ᵍ(e,y) in the halting branch and therefore L₂ᵍ ↔ ρ_S. A proof of L₂ᵍ would prove ρ_S. A proof of ¬L₂ᵍ would prove ¬ρ_S. Con(S) rules out both, and T is a subtheory.

**Verifier comparison.** Under Con(S), every standard gate check passes. Thus V and Vᵍ agree on every standard pair, even without assuming Δ true externally. S proves L₂ but cannot prove L₂ᵍ. Indeed S cannot prove verifier equality, since equality would transport L₂. U, by contrast, contains the universally closed equality of the two FP predicates under that same metahypothesis. Agreement in the standard model is insufficient for transferring a proof in an effective theory. Compare the analogous warning about presentations in [Aaronson, §3.1, pp. 7–8](https://www.scottaaronson.com/papers/indep.pdf#page=8).

## Z2 and L5 · Exact bridges for natural targets

Here is a choice of presentations for which the internal implications can be checked in U. The targets use polynomial clocks. The hypothesized c still uses the original v1 search clock. Write SAT(F) for ∃a V(F,a) and C₂(c) for ∀y ¬W₂(c,y). By pairing and output verification U proves C₂(c) → ∀F (S₂(c,F) ↔ SAT(F)).

**Trace convention.** Use the [L5 canonical traces](../L/logic.md) extended to both halt states and the full output word. A decision machine is a v1 table with ignored output. For a verifier the input is the original pair encoding of (F,u), and for a transducer the output is the emitted word. A clocked computation requires a valid initial-to-first-halt trace within (N+2)^d steps on N input bits. Require a trace to exist on every input and all such traces to give the prescribed result. Compare powers by capping at trace length plus one. Thus trace checks with d as data are FP, although producing arbitrary traces need not be. Quantified exponents are positive numbers in shortlex, not a schema over external exponents.

**Uniform specialization fact.** For each fixed FP bit or word function f(c,x) there is a fixed table for f with c supplied as constant data by an initialization chain. That chain writes the m=|c| bits and delimiter on work tape A and rewinds before entering the fixed computation. A reserved encoding of the delimiter, e.g. paired bits 00,01 and 11, avoids ambiguity. Its input head stays at the left sentinel until initialization ends. A fixed multitape computation can be scanned as a marked tape with consecutive tracks, one step by a bounded number of passes, using O(time+input length+1) cells, and the fixed alphabet can be block encoded. Append output in order. Thus the O(m+1) states, their serialized table e_f(c) and the full trace t_f(c,x) are FP constructible in their available inputs. Choose a fixed K large enough that time ≤ (m+N+2)^K. Use d(c)=K(m+1) since m+N+2 ≤ (N+2)^(m+1). This absorbs the initialization even at N=0.

The universal statements that the generated code is valid, the generated trace passes its clocked check and **every** passing trace has the asserted result f(c,x) belong to U by standard correctness. Their matrices use only FP tests. This supplies actual descriptions for nonstandard c as well. In PA and ZFC for the particular f=S₂ use the direct bounded transition scan, output verification and fixed parser, with induction on simulated steps, scanned fields and clause indices. Equality of any two canonical traces follows by induction to the earlier halt. These bounded loops and the scan simulation above establish the polynomial bound internally. No appeal to all true universal axioms in PA is needed.

For each row let Ψ deny the displayed upper bound. In U + C₂(c) the following witnesses prove it, hence U ⊢ Ψ → L₂.

| Upper bound denied by Ψ | Witness and exact scope |
|---|---|
| ∃e,d ∀F,a [V(F,a) → ∃w Trace⁺(e,F,d,w)] with Trace⁺ requiring verified success | For d=2 use c and its bounded trace term. Negation of this upper bound is L's Φ. For each fixed standard d≥2 the same argument works. |
| ∃e,d deciding SAT on every F, whose negation is Δ | Apply specialization to f(c,F)=S₂(c,F). The verified bit is the decision. |
| ∃e,d,k verifying the complement of SAT, with ∀F [¬SAT(F) ↔ ∃u (|u|≤(n+2)^k ∧ Accept(e,d,F,u))] | Use the complement of that bit ignoring u, k=1 and the empty certificate. Complement includes malformed strings. This presents the NP vs coNP target. |
| ∃d ∀s ∃C [C has n=\|s\| inputs and ≤(n+2)^d gates, ∀F of length n, C(F) ↔ SAT(F)] | Unroll the fixed joint S₂ computation on c,F, hardwiring c. Use constants and fan-in two gates. Each of polynomially many time layers has polynomially many tape cells, head flags and state bits. Finite transition truth tables and binary OR trees compute the next layer. The generator on c,s is FP, and its size and evaluation identities are true universal FP tests. Use K large enough for gate count and d(c) as above. This includes n=0. This is SAT ∈ P/poly in the standard model. |
| ∃e,d,k a total proof transducer with range UNSAT and every F in that range having a preimage of length ≤(n+2)^k | Map p to p if ¬S₂(c,p), otherwise to the fixed empty-clause word 000001. Use specialization and k=1. Here UNSAT means all strings outside SAT. For well-formed CNF contradictions add the syntax test. The construction establishes existence for this range and says nothing about a chosen calculus. |

For the traditional TAUT range choose a fixed propositional grammar with FP evaluation and bounded assignment length. Let Q(A,u) be the FP test that A is malformed or u falsifies A, with empty u allowed for malformed A. By the [L3 extension and projection clauses](../L/logic.md), U proves ∃u Q(A,u) ↔ SAT(f_Q(A)) with a polynomial length bound on u included in Q. In the last row substitute S₂(c,f_Q(p)) for S₂(c,p) and a fixed tautology for the default. No polynomial simulation by Extended Frege follows. For the standard equivalence use [Cook–Reckhow, Propositions 1.1 and 1.4, pp. 37–38](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf#page=3). The SAT presentations name complete problems, using [Cook–Levin for CNF, Theorem 5.1](https://www.cs.cmu.edu/afs/cs/academic/class/15750-s17/ScribeNotes/lecture36.pdf#page=7) and the explicit dense unary translation in [L2](../L/logic.md). No claim of interderivability for arbitrary encodings in weak theories is used.

## Two directions

Each entry states what would exclude the indicated proof. The weak-system entries concern the exact presentations above. For an interpreted subtheory the translations must preserve the target and negation.

| Theory and sentence A | Excludes a proof of A | Excludes a proof of ¬A |
|---|---|---|
| PA or ZFC, H_M ∉ P | Con(T) and ρ_T unprovable | Con(T) and ¬ρ_T unprovable |
| S and its base T, L₂ᵍ using M_S | Con(S) and ρ_S unprovable in S | Con(S) and ¬ρ_S unprovable in S |
| U, U + bounded induction, translated universal PV₁ or the [L3 interpretation](../L/logic.md), ordinary L₂ | NoRef₂ via L1 and L3 | P ≠ NP and standard soundness |
| Same weak systems, Φ or Δ | NoRef₂ and the internal bridge | P ≠ NP and soundness |
| Same weak systems, no verifier for UNSAT or no polynomially bounded TAUT proof system | NoRef₂ and the specified bridge | NP ≠ coNP and soundness |
| Same weak systems, SAT ∉ P/poly | NoRef₂ and the circuit bridge | NP ⊄ P/poly and soundness |
| All true universally closed bounded axioms, L₂ or those Ψ | Absence of a uniform polynomial failure bound, by L4 and U inclusion | Standard truth of the particular sentence |
| PA or ZFC, ungated L₂, Φ or Δ | **Open.** Even a proved Ψ → L₂ needs T ⊬ L₂ for this route | P ≠ NP and appropriate soundness suffice. Consistency alone supplies no such step here |

There is no general FP extraction from PA or ZFC. Both prove ∀x ∃y [|y|=2^|x|] by finite recursion, with an FP length test and no FP output bound. NoRef₂ remains open. In particular none of the internal implications alone supplies either direction of ungated strong-theory independence.

## Independent review of L and literature

* **L1–L2 pass under the stated semantics.** Universal truth descends to the term hull since quantifier-free truth is absolute there. A finite cover of valid codes collapses by FP testing and the one-bit invalid fallback. Standard correctness is an axiom of U. Excluding a proof of ¬L₂ uses truth separately.
* **L3 passes for the specified polynomial bit bounds.** The two open implications use opposite certificate maps, c remains free throughout, and extraction from a verified output needs no bounded induction in the model. Shortlex rank preserves the required length bound. Endpoint bisection assumes no monotonicity. This does not verify a fresh PV₁ arithmetization.
* **L3a and [L3b](../L/delta.md) pass.** Each legal finite prefix extends via least valid answers off its domain. Determinism preserves repeated queries. Thus the uniform polynomial bound still applies when a first failed simulation is reached. The single real answer at that query suffices by extension. A syntactic term for the finite alternatives can evaluate extra default queries. It need not have exactly one answer node. Nothing here eliminates the last actual call.

| Baseline reference | Precise direction and first mismatch |
|---|---|
| [17 · Chen et al., Def. 1.1 and Thm. 1.2](https://theoretics.episciences.org/12881/pdf#page=3) | For the P versus NP instance, separation implies constructive separation for paddable complete languages. For each decision algorithm there exists a refuter on unary lengths succeeding infinitely often. This supplies neither a single code-input FP selector nor an assignment with every error. |
| [18 · Chen, Li and Oliveira, Thms. 1.1, 1.3 and 4.5](https://arxiv.org/pdf/2404.11841#page=3) | For each fixed nondeterministic polynomial-time machine and threshold, some polynomial degree gives an unprovable co-nondeterministic circuit lower bound in intuitionistic IS¹₂. The upper-bound result has its own formalization for each fixed degree. No classical transfer to the v1 statement follows. |
| [19 · Li and Oliveira, Thm. 1.2, Cor. 1.4](https://arxiv.org/pdf/2305.15235#page=6) | Tᶦ_PV cannot prove their strong lower bound at level i, with sizes n^d versus 2^(n^δ) and disagreement parameter 2^n/n. APC₁ corollary uses i=3. The quantified average-case lower bound is distinct from a witnessed worst-case failure. |
| [20 · Bydžovský, Krajíček and Oliveira, Thm. 1.1](https://arxiv.org/pdf/1905.12935#page=4) | Each fixed k admits a formula whose infinitely-often size n^k upper bound is unprovable for the stated theory/class pairs, including S¹₂(PV)+True₀ and NP. The formula may depend on k. This excludes an upper-bound proof. |
| [21 · Atserias, Buss and Müller, Thm. 7](https://arxiv.org/pdf/2303.01016#page=6) | V⁰₂ is separately consistent with the α and β NEXP circuit lower-bound schemes for their universal machine. This excludes corresponding upper-bound proofs. |
| [22 · Atserias and Müller, Thm. 1.2](https://arxiv.org/pdf/2604.25251#page=3) | S¹₂ is consistent with the µ scheme for EXP, and its two-sorted variant with the α scheme. Again this excludes corresponding upper-bound proofs. Neither scheme concerns the v1 SAT machine. |
