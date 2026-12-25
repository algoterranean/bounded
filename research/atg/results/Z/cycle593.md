# Z593 — strategic audit: exact bare-PV target, quantifier obstruction, and acceptance gate

This cycle deliberately stops extending finite constructor and profile subfragments. The success condition is not a larger family of partial local consistency lemmas; it is the original marked fixed-quadratic lower-bound statement at the bare bounded-arithmetic endpoint. References: [PI203](../../proofs/padded_type482.md), [L468](../L/cycle468.md), [L404](../L/cycle404.md), [Z32](cycle32.md), [L564](../L/cycle564.md). No new Lean proof claimed.

## 1. The exact sufficient theorem

Let T be the actual bare universally axiomatized PV₁ in the original language. Let V(e) mean that e is a valid code of the original native machine, and W(e,w) the original actual checked lower-bound witness predicate, including marked Good input, verifying answer, genuine chronological trace and failure at Q=(n+2)² (not a new verifier). On valid codes L₂ is ∀e(V(e)⇒∃w W(e,w)); retain its original invalid-code default. The standard interpretation has all PV functions. The original conjectural implication is:

    P≠NP ⇒ T⊬L₂.

Standard P≠NP already gives standard truth of L₂. Standard truth is not enough to force nonproof. In particular L₂ truth does not assert that its total search relation W is outside FP.

Here is a precise sufficient construction target, equivalent to the desired nonproof under the given premise rather than a stronger unidentified conjecture. Use fresh c. Enumerate all actual universal T ground axiom instances over the full PV term language with c, all terms/atoms, and the direct-term constraints

    V(c),       ¬W(c,t(c))      for every ordinary fixed PV term t.

Let C_N be the actual nested finite CNF in L468/PI203, with equality equivalence, actual same-symbol function congruence, actual relation congruence and literal Boolean structure preserved by definitional CNF conversion. Prove a single metatheorem:

    Assuming standard P≠NP, for every standard N, C_N has a
    satisfying Boolean assignment (with exactly these clauses).

No uniform polynomial-time assignment algorithm is required. Indeed, a family of independent per-stage satisfying assignments suffices; project them to earlier terms, take an infinite coherent branch by finite branching, then quotient the actual full term algebra by equality. Every universal PV axiom holds because its arbitrary element assignments have term representatives and corresponding ground instances. Every potential witness in this generated model is a term value t(c), and its no-witness clause occurs. Hence the model satisfies T+¬L₂, proving bare nonproof by soundness. Conversely a model of T+¬L₂ supplies such finite assignments, so this is the exact missing condition, not another problem whose relevance is only speculative. PI203 padded clock type is equivalent without needing standard truth or changing raw code e; direct terms are preferable for an authenticity test because they avoid the clock evaluator's extra operational machinery.

Equivalent proof-specific sufficient condition: under P≠NP, for each **finite list of specific PV terms** t₁,…,t_k, T+V(c)+∧ᵢ¬W(c,tᵢ(c)) is consistent. To avoid merely restating consistency, a concrete proof must construct partial-algebra assignments for the corresponding *all genuine finite axiom-instance* constraints. Universal witnessing/first-passing portfolio explains why one T proof of any finite coverage disjunction already proves L₂; there is no need to establish that no *externally true* FP refuter exists.

## 2. Three quantifier changes that must not be hidden

- Standard truth: ∀ standard e valid, ∃ standard w passing W. This follows from P≠NP.
- Semantic NoRef₂ (stronger): ∀ standard polynomial-time r, ∃ standard valid e with ¬W(e,r(e)). This implies bare nonproof by witnessing, but the project has not derived it from P≠NP. Even a true FP refuter r need not have a PV proof of its correctness. NoRef₂ cannot be silently substituted for bare nonproof.
- Required bare nonproof: there is no finite T proof of ∀e(V(e)⇒W(e,t(e))) for any fixed term t. Equivalent to the finite diagram theorem above; allows a standard true refuter whose correctness is unprovable. The witnesses to finite-stage satisfiability are assignments to a partial algebra of named terms, not necessarily a standard e. If a true standard refuter exists, taking e standard and evaluating all function symbols ordinarily fails at its term's constraint. Requiring such standard realizations assumes precisely the stronger obstruction.

In particular, (i) demonstrating every finite syntactic fragment of constructor equations in standard naturals, (ii) demonstrating a hard genuine native source chart or affine cover, (iii) producing many satisfying sampled diagrams after deleting constraints, or (iv) proving high-degree/difficult SAT for other families of CNFs, is insufficient. They might support the missing theorem only with an explicit map from *each actual C_N* to a construction that preserves **all** clauses and enforces all no-witness literals. The valid-code row, already known actual false targets, arbitrary PV function equations, and congruence between genuinely overlapping nested term applications cannot be dropped. Being nonstandard does not license changing the original universal defining axioms. Compactness is not the bottleneck after all-stage SAT; finite preservation is.

## 3. One rigorous execution/test of a proposed stage invariant

Stage-authentication gate, recommended next work item rather than another peripheral theorem:

1. Freeze an exact recursively enumerated presentation of actual bare PV₁ (including its permitted induction-derived universal axioms as in the established presentation), original Valid and W syntactic definitions, term grammar and actual checked ground formulas. Choose direct term C_N first. A manifest should record presentation/version, term ID, symbol and argument IDs, actual axiom schema ID plus full substitution for every ground clause, source no-witness term and gate-expansion provenance. With no actual generator/manifest linked, do not label synthetic controls actual.
2. Produce a first nontrivial stage containing a real W(c,t(c)) exclusion and actual defining instances sharing one or more c-dependent nonconstructor symbols, plus all equality and same-symbol congruence clauses. Independently re-create the clauses from the manifest. Verify nestedness of stage projections. Do not accept a precomputed standard W outcome at c as an axiom.
3. Demand that a proposed ATG construction returns full E/A valuations over those actual terms, not only chart witnesses or choices of constructor values. Independently check *every literal original ground formula*, transitivity, function/relation congruence and every no-witness predicate. Then check the Tseitin extension by ordinary Boolean evaluation. An independently checked SAT assignment certifies that stage; an unsat result is accepted only with a verifiable propositional refutation and actual-instance provenance. As PI203 shows, the latter would yield a genuine bare proof of L₂ by substitution and first-passing selection, a decisive result in the opposite direction, not just a failure of the proposed construction.
4. A failed ATG assignment with a known SAT stage is only failure of that invariant, not failure of the conjecture. Passing many finite stages establishes only those stages. To close the theorem, give a metaproof that a candidate algorithm or nondeterministic certificate construction succeeds on arbitrary standard input N under P≠NP, or an independent existence proof for each actual C_N. The metaproof must expose exactly where the P≠NP hypothesis is used; no additional NoRef₂ or global width assumption. The stage generator can dovetail for N unary steps; no polynomial solver or uniform coherent computable branch is claimed.

Audit of present controls: the linked `experiments/padded482.py` explicitly tests synthetic completion/check tables, not authentic axiomatized ground diagrams. L468 supplies the exact mathematical generator and reduction, but those controls are not an execution of the acceptance gate. The next implementation deliverable should be the actual manifest-backed checker and first authenticated finite stage; this infrastructure is testable even if there is no current theorem for all N. Lean could formally verify the finite manifest evaluator/quotient model later, but a proof of an isolated prefix allocation fact is not evidence for the missing universal construction.

## 4. Natural formulation transfer if the missing theorem is proved

Write L⁺ for original two-sorted supplied-failing-trace sentence. Z32 identifies TV⁰⊢L⁺ iff PV₁⊢L₂ using the checked fixed polynomial witness formulation/RSUV bridge. L404 proves the relevant implications for its actually defined guarded or capped **full standard P≠NP-equivalent** search and decision statements S at TV⁰, in particular negative formulations only after TV⁰'s genuine supplied-clock trace totality and uniqueness. Its one-direction flat RSUV proof transfer is:

    PV₁⊢Sᵇ ⇒ V¹⊢L⁺ ⇒ PV₁⊢L₂,
    TV⁰⊢S ⇒ TV⁰⊢L⁺.

For search, specify d=2, cap M=Q if applicable, construct the fixed short ordinary power certificate, use checked trace existence and exclusion of success, and obtain the original failing trace. Decision needs the actual D400 wrapper, d=C fixed, genuine full trace, no timeout and copied YES witness; wrong verdict then supplies a satisfying input and genuine failed old run. A missing trace or false timeout is not a negative success certificate. No blanket equivalence between arbitrary standard-equivalent sentences is used.

Thus if §1 is achieved under P≠NP, TV⁰ and bare PV₁ cannot prove these specified S (respectively Sᵇ), and soundness plus their standard P≠NP equivalence excludes proofs of negations. This yields conditional independence of those natural full formulations at the endpoint. It does not automatically include every equivalent coding, stronger axiomatic systems, the stronger semantic NoRef₂, or the weak intermediate theories' trace existence; separately established old-language partial hierarchies are not a substitute for the endpoint.

**Strategic conclusion:** return the main research loop to §1 and the §3 gate. Every future local algebra or tensor contribution should name the actual C_N clause family it preserves, the constraints it does not yet preserve, and an authenticated test. If no credible transport into the actual diagram exists, its mathematical novelty belongs to a separate subsidiary project, not progress on the bare PV₁ implication.
