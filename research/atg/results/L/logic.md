# Logic audit · Track A v1 · cycle 1

## Target and exact negation

Write **L₂** for ∀e ∃y W₂(e,y) and **C₂(c)** for ∀y ¬W₂(c,y). Then ¬L₂ is ∃c C₂(c). Claim IDs below follow claims.csv. The labels of the three routes on paper p.14 use a different numbering.

**NoRef₂** is ∀R ∈ FP ∃e [Valid(e) ∧ ¬W₂(e,R(e))]. Its negation is ∃R ∈ FP ∀e [Valid(e) → W₂(e,R(e))]. These external quantifiers range over fixed standard algorithms. The central conjecture is (P ≠ NP) → NoRef₂. A refutation needs P ≠ NP together with one such universal R. Both the conjecture and unconditional NoRef₂ remain open here.

**Results for review.** U proves L₂ exactly when ¬NoRef₂. This equivalence survives adding bounded induction. With all true universally closed bounded axioms the exact criterion is instead a common polynomial bound on failure length. A new intermediate characterization below allows named total search axioms and a fixed number of calls. No separation of the criteria is asserted for W₂.

## Language and model

Use the standard structure S on finite bit strings, with constants, pairing, and a symbol for every total deterministic polynomial-time function of fixed arity. Predicates use characteristic functions. U consists of all true universal closures of quantifier-free formulas in this language. Use classical first-order consequence. The compactness and proof/semantic equivalences used below are [Scanlon, Theorem 16.1](https://math.berkeley.edu/~scanlon/225af13lectures/ModelTheoryNotes.pdf#page=79) and [Classical Logic, Theorems 18, 20–21 and Corollary 22](https://plato.stanford.edu/entries/logic-classical/). Function symbols may equivalently be presented by graphs with existence and uniqueness. No effective enumeration of true axioms is used.

Exactly as in the [specification](../../baseline/Track_A/Geometry_and_Independence_Research_Plan.pdf#page=3), S₂(e,F) includes acceptance **and** V(F,out₂(e,F)) by the inclusive quadratic deadline. Totalize out₂ by the empty string on unsuccessful runs. W₂ rejects malformed pairs, otherwise it means V(F,a) ∧ ¬S₂(e,F) for y = 1^|F| 0 F a. Thus any successful output works and any verified failure is allowed. For invalid e the one-bit word 0 pairs the empty formula with its empty assignment and witnesses failure. Validity, projection, pairing, V, S₂, out₂, W₂ are FP operations. Scanning all code bits on every simulated step remains polynomial in the combined lengths. No cost is added to the native clock.

## L1 · Two witnessing directions

1. A selector correct on valid codes becomes correct everywhere by the invalid-code rule. Its universal correctness axiom belongs to U, so existential introduction proves L₂.
2. Suppose U proves L₂. Adjoin a fresh c and the set of literals ¬W₂(c,t(c)) for all one-variable terms, including constant terms. In any model M of this set and U, take H = {tᴹ(c)}. Constants belong to H and applying a function to term values gives another term value. Quantifier-free evaluation agrees in H and M by induction on terms and formulas. Universal axioms therefore descend. Then H satisfies U + C₂(c), contradicting the proof. Compactness supplies finitely many terms t₁,…,tᵣ such that U entails ∀e ⋁ⱼ W₂(e,tⱼ(e)). In particular this holds in S.
3. Each term has polynomial length and time by structural induction. For a node f with child bounds pᵢ, compose a monotone polynomial bound for f with 1 + Σpᵢ and add the child times. Evaluate the fixed finite list, test W₂ on each candidate and select the first passing one, with arbitrary default on total failure. Time and output length are polynomial in m = |e|. This is a standard selector. Compactness makes no promise of computing its code from an enumeration of U.

For the converse model construction assume NoRef₂. Every finite term list misses a *common valid* input, since a list covering all valid inputs would give the selector above. Add Valid(c) and the omitted-term literals to the elementary diagram of S, naming all standard strings. Every finite part has a standard realization, so compactness gives **S ≺ M**. The term hull satisfies **S ⊆ H ⊆ M** and **H ⊨ U + C₂(c)**. With P ≠ NP, every standard code has a standard witness by L2 below. For each fixed standard length only finitely many strings exist, as expressed by a true universal list assertion. Hence |c| exceeds every standard integer. M satisfies L₂ by elementarity, so at least one failure for c lies outside H. The inclusion H ⊆ M is then non-elementary.

A sound universal PV₁ presentation translated axiom by axiom into U inherits U's nonprovability. For such a universal theory the same hull and compactness proof gives a finite disjunction **provable in that theory** from a proof of L₂. An internal first-success case split is available if its conditional equations and the W₂ test are internally proved. In the reverse direction standard selector correctness is a true universal sentence. There is no inference putting every such sentence among PV₁'s theorems. For the presentation convention see [Buss, pp. 20–21](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf#page=21).

## L2 · The two independent assumptions

If S satisfies C₂(e), the fixed verified-success predicate S₂(e,F) agrees with satisfiability on all F. The forward implication follows from the verified output, the reverse from applying C₂(e) to the pair of F with any witness. This predicate belongs to P for fixed e. The usual CNF language reduces to v1 by indexing distinct variables densely and using unary strokes, costing at most quadratic length in a conventional explicit literal list. Preserve empty clauses, the empty conjunction and polarities. Use [Cook–Levin for CNF, Theorem 5.1](https://www.cs.cmu.edu/afs/cs/academic/class/15750-s17/ScribeNotes/lecture36.pdf#page=7). Thus P ≠ NP implies S ⊨ L₂ and excludes a proof of ¬L₂ in any theory sound here. NoRef₂ separately excludes a proof of L₂ in U by L1 and in translated subtheories. Together they yield conditional independence. NoRef₂ alone does not give the standard truth step.

## L3 · Explicit elimination and induction

Fix **any** M ⊨ U + C₂(c). The following construction is external induction on each standard bounded formula. It uses c as an ordinary argument, even at nested stages. A bound permits polynomially many **bits**, possibly depending on previous parameters. For numerical u ≤ t use the order described below and impose that order test as well. Do not permit |u| ≤ value(t) with exponentially large value and no polynomial bit bound.

**One existential.** Suppose the matrix has already been replaced in M by a quantifier-free P(z,u), where z includes all parameters and c. Write B(z,u) for the actual bound test and b(z) for a nonnegative FP-computable length majorant polynomial in the joint argument lengths. Put Q(z,u) = B(z,u) ∧ P(z,u). Use a field of b+1 bits for a one-hot length ℓ between 0 and b, plus b payload bits. Require payload zeros after ℓ. This represents the empty string and preserves leading zeros.

Fix a Boolean circuit for the check that the field is canonical and Q holds on its decoded prefix, specialized to z. For clarity, unroll the fixed polynomial-time checker's deterministic computation for a polynomial number of steps, retaining absorbing halted configurations. Each time layer updates cells, scanned symbols, heads and finite state by Boolean gates on the preceding layer. A polynomial tape interval suffices since heads move by single steps. Hardwire z, leave the field as inputs, and require the final acceptance bit. Use gates of fan-in at most two. For every gate append the clauses forbidding each inconsistent local truth-table row, pins for constants and the positive output unit. Give all wires contiguous positive indices, adding harmless tautologies for any otherwise unused input wires. Emit the v1 unary CNF **f(z)**. For g wires this uses O(g²) bits. No witness is needed to build f.

* **E(z,u)** pads the canonical field and evaluates the wires in order, returning exactly one bit per index. It returns a fixed default for an oversized u.
* **D(z,a)** reads the designated field of a and returns its indicated prefix, with a fixed default on malformed input.

These are total FP terms. Gate evaluation proves the first clause below in S. For the second, every satisfying assignment respects each gate by its local clauses. Induction on the finite gate order forces the output and validates the field and Q. Thus U contains the universal closures of

    Q(z,u) → V(f(z), E(z,u))
    V(f(z),a) → Q(z,D(z,a))
    S₂(c,F) → V(F,out₂(c,F))
    V(F,a) ∧ ¬S₂(c,F) → W₂(c,pair(F,a)).

The first and fourth clauses plus C₂(c) give ∃u Q(z,u) → S₂(c,f(z)). The third and second give the converse with witness **D(z,out₂(c,f(z)))**. These universal assertions avoid an induction on a nonstandard circuit inside M. Compare [Pich, Theorem 3.1(a,b), p. 9](https://www.karlin.mff.cuni.cz/~pich/pcpba.pdf#page=9). The universal clauses above come from the explicit v1 encoding. Pich's theorem alone does not establish its unary recoding inside PV₁.

**Composition.** For ∀u [B(z,u) → θ(z,u)] negate the just-constructed test for ∃u [B(z,u) ∧ ¬θ(z,u)]. For ∀u≤t(x,c) ∃v≤s(x,c,u) θ first build the inner test with (x,c,u) free, then negate the outer test for a bounded u failing it. No hidden uniform upper bound independent of u is needed. The outer field bounds |u|, and composition of polynomial bounds controls the inner circuit. All Boolean connectives commute with replacement. Each fixed formula yields one open predicate with c. No internal truth predicate over formula codes is used.

**Arithmetic translation.** Identify a word w with its shortlex rank 2^|w| − 1 + val(w), a bijection starting at ε ↦ 0. Binary rank and inverse are FP. Interpret 0, successor, addition, multiplication, half, numerical bit length (zero at 0), smash x#y = 2^(bitlength(x)·bitlength(y)) and ≤ by operating on ranks and mapping back. Rank bit length differs from word length by at most one. The translated BASIC axioms are true universal sentences. A numerical bound u ≤ t forces |u| ≤ |t|. For the exact schemas see [Buss, §2.3, pp. 8–9](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf#page=8).

For each open predicate P(i,z), if P(0,z) and ¬P(a,z), binary bisection of [0,a] retains true left and false right endpoints. It needs at most the numerical bit length of a iterations, regardless of monotonicity. The function j(a,z) returning the final left endpoint with a default otherwise is FP. Its universal guarantee in U is j<a ∧ P(j,z) ∧ ¬P(j+1,z) under those premises. Apply it to the translated predicate with **all** parameters, including c. Any counterexample to induction contradicts the successor premise. This gives every standard bounded IND instance. For PIND, apply IND to ∀i≤a P(i,z) as a property of a, using half(a+1) ≤ a and the PIND premise. This covers Buss T₂ and S¹₂ in the specified interpretation, with the v1 predicates in the expanded FP language. A separate native coding in a smaller language requires its own equivalence proof.

**Consequence.** Let I denote all those bounded induction axioms. For *any* added sentences Γ in the original language, U+Γ+I ⊢ L₂ iff U+Γ ⊢ L₂. Indeed every countermodel of the latter expands by naming its perfect c and already satisfies I. This is conservativity for this target and does not require Γ to be universal. The same argument applies to each sentence Ψ with U ⊢ L₂ → Ψ, since ¬Ψ forces ¬L₂. The opposite implication Ψ → L₂ has a different use below.

## L4 · All true bounded axioms

Let B consist of all standard-true universal closures of bounded formulas as defined above. Put

    PB ≡ ∃ standard k≥1 ∀e ∃y [|y| ≤ (|e|+2)^k ∧ W₂(e,y)].

Then **B ⊢ L₂ iff PB**. If PB holds, the sentence for that fixed k is an axiom of B. In fact one true universally closed bounded existential with open matrix suffices. Conversely ¬PB says ∀ standard k≥1 ∃e ∀y [|y|≤(|e|+2)^k → ¬W₂(e,y)]. Invalid programs cannot serve. Add these omissions for a common c to the elementary diagram of S. Each finite subset is realized by taking the largest exponent. In the resulting M ≻ S let K be the union over standard k of all strings of length ≤ (|c|+2)^k. It contains c and all constants. For finitely many inputs take the largest of their exponents. Every fixed FP operation has a true universal polynomial length bound and its output belongs to K after increasing the standard exponent, since |c|+2 ≥ 2. Every bounded quantifier at parameters in K ranges over exactly the same eligible words in K and M, by that same bound and retention of **all** shorter words. Induction on formulas, allowing bounds to depend on earlier variables, gives bounded absoluteness. True universal closures descend, so K ⊨ B + C₂(c). K need not be the term hull H. The latter need not retain every word below a bound.

All bounded induction instances also hold in models of B. For successor induction use the true bounded version with the step premise restricted to i<a and conclusion at a, universally closed in a and all parameters. L3 by itself gives no proof that a hull satisfies B.

**D1 dependency.** For unbounded standard k suppose page 5 supplies FP lists e₁,…,eᵣ and decoders Dₖ with ∀X [(∃a V(X,a)) → ∃i ∀y ((|y|≤(|eᵢ|+2)^k ∧ W₂(eᵢ,y)) → V(X,Dₖ(X,i,y)))]. If PB holds choose such a k dominating its exponent. A certificate for unsatisfiability consists of one in-window failure per listed code, each yielding a rejected decoded assignment. PB supplies certificates for all no-instances. For a yes-instance the good index prevents every certificate. At most r replies of polynomial bit length in |X| are checked. Thus UNSAT ∈ NP and CNF completeness implies NP = coNP. Consequently **D1 + NP ≠ coNP** excludes PB, hence excludes B ⊢ L₂. NP ≠ coNP implies P ≠ NP by complement closure of P, so standard truth excludes B ⊢ ¬L₂. D1 remains unproved. A single failure off the planted family can defeat one index without defeating the existential choice.

For comparison D1 + P ≠ NP excludes an FP selector: choose k covering its running-time output bound, apply it to each code, and test all decodings. This argument uses its actual replies. Merely having PB does not supply the selector. In either proof the exponent bounds full pair length in **code bits**, including constants.

## L3a · Intermediate theories with named search axioms

Here is a target-specific extension for review. Let Γ be any set of true axioms ∀x ∃u Aⱼ(x,u), where Aⱼ is open in the v1 FP language and includes |u|≤pⱼ(|x|) for a fixed polynomial. Allow tuples by packing. Then

    U + Γ + I ⊢ L₂
      iff
    ∃ finite J ⊆ indices(Γ), ∃ fixed term t using FP symbols and
    unary answer symbols hⱼ for j ∈ J, ∀ standard e, ∀ valid answer
    functions hⱼ, W₂(e,t(e,h)).

Here validity means ∀x Aⱼ(x,hⱼ(x)). Answer functions can be computationally unbounded. A term makes a constant number of possibly adaptive calls and otherwise takes polynomial time. Identical questions to the same symbol must receive identical answers. This is an external characterization, with no access added to the native machine.

*Forward.* Remove I by L3 and choose the finite set used by a proof. Replace those axioms by ∀x Aⱼ(x,hⱼ(x)). This universal expansion implies the original axioms and therefore L₂. The L1 omitted-term argument in the larger language yields finitely many expanded terms covering all standard e and **every** valid interpretation of the new symbols. Compose their W₂ tests and first-success choice into one term. Length and local time bounds follow by induction, using pⱼ at each answer node. The calls count as oracles.
  
*Reverse.* Order all answer nodes from children to parents. Replace each answer by a fresh variable uᵢ with query qᵢ(e,u₁,…,uᵢ₋₁). The conjunction of their A-tests and equal-answer implications for repeated same-symbol queries implies W₂ on the flattened term. This is a true universal FP sentence: any consistent standard finite answer table extends to total answer functions, taking the least shortlex valid answer elsewhere. Hence that implication belongs to U. In any model of Γ, choose answers successively by its existential axioms, reusing prior answers for repeats. The implication yields L₂. This uses a fixed standard number of existential instantiations. An input-dependent polynomial number is outside this proof.

This places L1 and L4 on a common scale. Empty Γ gives L1. Taking all true polynomially bounded total open search axioms already gives exactly the PB threshold, since the resulting theory lies within the consequences of B and includes the bounding axiom whenever PB holds. An arbitrarily chosen *fixed* subset is characterized by the displayed term condition. No strict hierarchy or novelty in the general witnessing method is claimed.

## L5 · Transfer direction and natural sentences

Let Trace(e,F,d,w) require w to be a canonical finite sequence of the initial configuration through first accepting halt, with every local rule checked, output verified, and step count T ≤ (|F|+2)^d. Use length-prefixed fields for states, positions, tape prefixes through the high-water mark, and output so the transition check includes the last emission and forbids post-halt steps. Represent the exponent numerically in shortlex. The comparison uses binary repeated squaring capped at T+1, hence polynomial time in the bit lengths including w. For d=2 an FP term tr₂(e,F) records the run with O((n+2)²) configurations, each of size O(m+(n+2)²) including field overhead, or returns a default on failure. Therefore U contains the universal assertion

    S₂(e,F) → Trace(e,F,2,tr₂(e,F)).

For **Φ** = ∀e ∀d≥1 ∃F,a [V(F,a) ∧ ∀w ¬Trace(e,F,d,w)], instantiate d=2. The assertion above and pairing give U ⊢ Φ → L₂. This uses only one direction of trace correctness. For fixed standard d≥2 the universal implication S₂ → S_d also belongs to U and gives L_d → L₂. In S a counterexample to Φ is a fixed polynomial-clock perfect code, which contradicts P ≠ NP as in L2. This suffices for the truth direction without translating an arbitrary variable exponent into one FP simulation.

| Formal sentence | Base language | Interpreted theory | What excludes a proof of the positive sentence | What excludes a proof of its negation |
|---|---|---|---|---|
| L₂ = ∀e ∃y W₂(e,y) | FP strings | U, U+I, or translated subtheory | NoRef₂, L1 and L3 | P ≠ NP, L2 and soundness |
| L₂ | FP strings | B | ¬PB, e.g. D1 and NP ≠ coNP | P ≠ NP and soundness |
| L_d or Φ as above | FP strings with fixed simulators or trace checker | U or U+I | NoRef₂ and the displayed internal implication | P ≠ NP and soundness |
| Same L_d or Φ | separate PV₁ formalization | sound universal translated presentation | NoRef₂ via embedding its proofs into U for the same syntax. A different encoding needs a translation | P ≠ NP and soundness after matching standard meaning |
| ¬∃ polynomial-clock SAT decider | clocked decision traces | arbitrary T | Need T ⊢ C₂(c) → ∃ verified decision code for the chosen representation, uniformly in c | P ≠ NP and soundness for that encoding |
| ¬∃ NP verifier for UNSAT | bounded certificates and clocked programs | arbitrary T | Need a complementing verifier construction inside T on arbitrary internal codes | NP ≠ coNP and soundness |
| SAT ∉ P/poly | circuit descriptions at each length | arbitrary T | Need internal unrolling with code-size coefficient, all small lengths and actual descriptions | Requires its own circuit hardness and soundness |
| No polynomially bounded propositional proof system | quantified proof checkers | arbitrary T | Need an internal construction of one sound, complete, polynomially bounded system from C₂. This does not settle a specified system | NP ≠ coNP for standard Cook–Reckhow coding, plus soundness |
| Ungated L₂ or Φ | arithmetic or set theory | PA or ZFC | No target-specific countermodel or applicable general FP witnessing step supplied | Standard truth and soundness would suffice |

For proof systems see [Cook and Reckhow, Propositions 1.1 and 1.4, p. 38](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf#page=4). The conditional entries name missing obligations. A proof Ψ → L₂ transports **unprovability of L₂** to unprovability of Ψ in the same theory. It cannot supply truth of Ψ. Provability in a stronger theory likewise cannot be ruled out solely by unprovability in its subtheory.

## Literature boundaries

* [Chen, Jin, Santhanam and Williams, Definition 1.1, pp. 3–4](https://theoretics.episciences.org/12881/pdf#page=3) allow a separate refuter per decision algorithm receiving a unary length and succeeding infinitely often. Here one code-input selector must produce a verified pair for every code in time polynomial in its description length.
* [Chen, Li and Oliveira, abstract p. 1](https://arxiv.org/abs/2404.11841) concern fixed-power co-nondeterministic circuit bounds in intuitionistic S¹₂. [Li and Oliveira, abstract p. 1](https://arxiv.org/abs/2305.15235) concern strong average-case circuit bounds at specific hierarchy levels. Neither supplies L1's missing NoRef₂ hypothesis.
* The consistency results of [Bydžovský, Krajíček and Oliveira](https://arxiv.org/abs/1905.12935) for fixed exponents, [Atserias, Buss and Müller](https://arxiv.org/abs/2303.01016) for NEXP in V⁰₂, and [Atserias and Müller](https://arxiv.org/abs/2604.25251) for EXP in S¹₂ (respective abstracts, p. 1) allow the relevant lower bound in a model. They exclude proofs of its **negation**. None is used as a proof of the opposite direction or as an assumption on SAT.

See [claims and cost ledger](claims.md) and [one-page delta](delta.md). All proofs here are mathematical drafts awaiting independent review.


