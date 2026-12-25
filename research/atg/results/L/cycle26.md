# L26 · Cofinal counterexamples for every fixed subquadratic exponent

L, revision 1. Independent logical audit of PI-28. The finite simultaneous installation is a **separate input** to this proof. This note checks its use in compactness and the exact additional hypothesis for a two-sided result. The native model and the marked two-sorted encodings are those of [L22](cycle22.md). The formulation has only a negative success test. No initial or complete execution witness is demanded from a refuter.

## Statement

Write m(E) for the bit length before adding the length marker, and n(Y) for the extracted formula length. Use the usual defaults on malformed words. Define

    P_β(E,c) ≡ ∃Y [Good(Y) ∧ n(Y) ≤ c·m(E)^β ∧ ∀Z ¬Succ(E,Y,Z)],
    Tail_β   ≡ ∃r ∀E [m(E)>r → P_β(E,1)],
    BigO_β   ≡ ∃r,c ∀E [m(E)>r → P_β(E,c)].

For fixed standard rational β=u/v with 0<β<2 the displayed comparison abbreviates n(Y)^v ≤ c^v m(E)^u. Thus no logarithm or real exponentiation is required in the language. The Z quantifier can instead be bounded by the polynomial canonical tableau ceiling. Adding a valid-input restriction in these tail statements makes no difference to the counterexamples.

**Conclusion under the finite input below.** There is one model of T₀ with valid codes E_i cofinal in the number sort by length, each failing P_β(E_i,1) for *all* standard rationals 0<β<2. For each such β and every c of that model, all sufficiently late E_i fail P_β(E_i,c). In particular neither T₀ nor V⁰ proves Tail_β or even BigO_β. Their negations hold simultaneously in this model. A falsifier of this deduction would require the finite input and failure of the asserted common-model conclusion. This is a scheme over standard exponents. It does not address an internally quantified exponent approaching 2 with a nonstandard denominator.

## Exact finite input

Fix a strictly increasing unbounded sequence of positive standard integers b_i, for instance b_i=i+1 for i≥0. For each finite list of indices, each fixed rational 0<β<2 and every fixed finite shallow dialogue on those inputs, assume there are arbitrarily large ordinary q with valid tables of state counts

    q_i=q^(b_i),     m_i=m(q_i)=q_i+1+36q_i(⌈log₂(q_i+2)⌉+12)

defeating the entire dialogue. At stage j a fixed nonuniform AC⁰ function of *all* the tables, q if desired, standard parameters and prior replies proposes a marked Y_j for a predesignated index i_j. For every Good proposal with n≤m_(i_j)^β the actual table E_(i_j) must succeed, and the reply is its canonical complete successful trace. Outside this condition the reply is a fixed default. The same request at the same index has the same response. All polynomial size exponents may depend on the finite fragment and its indices. No uniform bound in i is assumed.

If a base q input is not available to the dialogue, take it as hardwired unary advice at each fixed admissible input length. Distinct q give distinct marked table lengths. All lengths at a fixed finite set of indices are polynomially related. Off the specified dimensions supply arbitrary defaults. A construction for a finite initial segment suffices by ignoring unused inputs. This is a simultaneous **adaptive** assumption. Separate counterexamples for each table or each individual term would not suffice.

## Compactness

Start from the elementary diagram of the enriched standard two-sorted structure S of [L22](cycle22.md), naming only standard parameters in this diagram. Add a fresh number constant Q, fresh string constants E_i and fresh unary string functions G_i. These new symbols are used for the construction, never in the comprehension or induction language. Include Q>j for every standard j. Specify the ordinary valid-table condition with exactly Q^(b_i) initial state markers. This can be a bounded-number formula, or use an atomic name for this relation in the ambient diagram. In the latter case also keep the elementary facts that the actual code validity and length bounds follow from that relation. Require for all expanded string terms t, every index i and each standard rational 0<β<2

    Good(t) ∧ n(t)≤m_i^β  →  Succ(E_i,t,G_i(t)),
    |G_i(t)| ≤ (m_i+2)^C.

Here m_i=m(E_i) as a term, and C is one fixed standard integer, enlarged if necessary for the length marker and static width certificate. Indeed an eligible pair has n≤m_i² and at most 3n+1 unmarked pair bits. Its full tableau through (n+2)² steps has a fixed polynomial length in m_i+n+2. Choose C also large enough for the default. **Do not impose a default for each individual smaller cap.** That could conflict with a larger cap in the same fragment.

Close any finite fragment under occurrences of G_i, including calls buried in number terms and terms on the right-hand side. Flatten the resulting finite syntax by increasing nesting depth. Include every used E_i and each index of these calls, even if its own validity clause was not mentioned. After fixing those indices every ordinary subterm runs in AC⁰ at a polynomial length budget by L22. Each new call is one dialogue stage for its fixed index. Take a single rational β<2 at least as large as all the fragment's exponents. All eligible smaller requests are then answered. The assumed final dialogue on ordinary large q supplies the interpretations of the finitely many calls. Extend each partial G_i by the default on unqueried arguments. Equality of two queried words need only be respected within the same i, which follows by the canonical choice. The standard structure satisfies the diagram independently of these fresh interpretations.

By [first-order compactness, Theorem 16.1](https://math.berkeley.edu/~scanlon/225af13lectures/ModelTheoryNotes.pdf#page=79), take a model M of all these requirements. Its old-language reduct extends S elementarily. Let H be the two-sorted term substructure generated by Q, every E_i and all standard constants using the old shallow functions and the G_i. Forget the fresh symbols for the final assertion. As in L22, old bounded-number formulas excluding arbitrary extra relations are absolute by the old least-witness functions, ordinary comprehension follows by the old parallel bit functions and induction descends on bounded intervals. The remaining old universal axioms descend by substructure. Thus H satisfies T₀. Every candidate Y in H equals an expanded term value. Each eligible candidate for E_i has G_i(Y) in H with the checked success property, defeating its universal negative test. This argument requires no totality assertion for G_i in the old theory.

## Cofinality and coefficients

For every number term a there exists a standard D_a with a≤Q^(D_a) in M. The analogous statement holds for the length of each string term. Indeed every old standard parameter is bounded by Q, and

    Q^(b_i) ≤ m_i ≤ (Q^(b_i)+2)^4

for all sufficiently large Q, by the true elementary length identities. The factor 36 is harmless for nonstandard Q. Compose standard polynomial bounds at the finitely many old function nodes and use the imposed ceiling at every G_i node. No new arbitrary predicate is a term-forming operation. This induction is external on each finite term. Therefore b_i eventually exceeds D_a and m_i>a in H. Standard constants alone would not give this conclusion, which is needed for a quantified threshold r.

For an arbitrary model coefficient c and fixed β choose a standard β′ strictly between β and 2. For all sufficiently large i we have c≤Q^D≤m_i^(β′−β), interpreted by clearing denominators. Hence P_β(E_i,c) would imply P_β′(E_i,1), impossible. This disproves both tail sentences in the same H. Thresholds in state count rather than code length are equally covered because q_i itself is cofinal.

## Standard truth and independence

The compactness implication above has no P versus NP premise. **Standard truth is separate.** A sufficient extra assumption for every Tail_β is that some L in NP has no polynomial-size circuit family correct on *all inputs at infinitely many complete lengths*, often written NP ⊄ i.o.-P/poly. Here agreement on a length means agreement on every input of that length, not on an individual input. This is stronger than NP ⊄ P/poly. Neither has been inferred from P ≠ NP.

Suppose Tail_β is false in the standard structure. There are arbitrarily long codes E solving every satisfiable v1 input of length through m^β within its native time. Invalid codes cannot be such programs since the empty formula gives an immediate failure. For any fixed NP language choose the polynomial-time many-one recoding into the v1 syntax from [D5](../D/cycle5.md), with output length at most (s+2)^a at source length s. On each of the arbitrarily large sizes m above take s=⌊m^(β/(2a))⌋. Then (s+2)^a≤m^β for large m, and m<(s+1)^(2a/β). Hardwire the corresponding table and evaluate on the recoded input through its deadline, accepting only after verification. Every yes input is covered and there are no false positives. This takes polynomial circuit size in s by direct clocked unrolling of the reduction, row lookup, tape update and verification, with the same fixed size exponent over these lengths. Keep one table per distinct s, and arbitrary default circuits elsewhere. Infinitely many s occur. This puts each NP language in i.o.-P/poly, contrary to the stated stronger assumption. Thus under this assumption Tail_β and BigO_β are true. Soundness then excludes proofs of their negations, giving **conditional two-sided independence** under the finite input and that hardness hypothesis.

By contrast NP ⊄ P/poly alone gives arbitrarily large state counts at which *every* table has a capped failure. If there were a successful-through-cap table at every sufficiently large q, choosing q=(s+2)^b for a sufficiently large fixed b would give polynomial-size circuits at **every** large source length by the same argument. This weaker conclusion does not make Tail_β true. It also does not establish a counterexample to Tail_β. No unconditional counterexample to eventual truth is obtained here.

One must distinguish the all-size assertion even under arbitrary asymptotic hardness. At q=1 the code has m=506. For β=1/3 the cap is 7. The always-accepting table with empty output succeeds on the empty formula, and there is no nonempty satisfiable formula within this cap. A literal already costs 15 bits including its enclosing clause. Hence the literal all-size assertion at this β is false in the standard structure. This finite example does not address any eventual assertion.

## Review limits

Check uniform polynomial ceilings for the canonical reply, fixed target indices after flattening, joint finite realizability at a common q, and the quantifiers of the infinitely-often hypothesis. The proof is analytical. The resulting cofinal codes can be very sparse in the model. No argument supplies a missing witness at every sufficiently large state count, and none removes the exponent cap in L⁻ or supplies a proof over the universal FP theory.
