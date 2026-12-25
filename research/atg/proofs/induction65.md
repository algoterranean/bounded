# PI-89 · The positive proof question through full bounded induction

Cycles 64–66. PI, Z and L. Use [Z32](../results/Z/cycle32.md), [Z64](../results/Z/cycle64.md), [L65](../results/L/cycle65.md), [PI-32](transfer.md) and [PI-68](execution51.md). No complexity assumption is needed for the proof comparison.

## Direct proof on the original machine

Take exactly the first-order PV₁ of Z32 and its named run test. Let L assert ∀e∃y W_run(e,y) and write P(e) for ∀y ¬W_run(e,y). For every set Γ of common-language sentences,

    PV₁ + Γ proves L    iff    S₂(PV) + Γ proves L
                        iff    T₂(PV) + Γ proves L.

The unions include all fixed finite levels and standard PV definitions. The proof also works separately for the true universal FP base and its corresponding bounded induction. Keep the entire program as an input to the following operations. It can be nonstandard.

Suppose a model of PV₁ + Γ has a counterexample e. The empty positive challenge excludes an invalid table. For any good pair the run sees only the formula. Its verified success S(e,F) is independent of the supplied assignment and implies verification of the emitted answer. Thus every represented satisfying assignment forces S(e,F). This uses the actual last update and frozen tail, including acceptance with emission. There is no uniqueness assumption about assignments.

Fix an open polynomial-time test Q(z,u) including a bound u≤t(z). There are PV terms f,E,D satisfying the universal compiler implications

    Q(z,u) ⇒ V(f(z),E(z,u)),
    V(f(z),a) ⇒ Q(z,D(z,a)).

The input z can include e. [L65a](../results/L/cycle65.md) checks the gate construction by structural recursion with padded widths for inputs and intermediate results, then encodes the computation by clauses with unary names. The proof checks both directions for all assignments, including the required output length and extraction of the bounded witness. [Buss conservation as stated by Krajíček, Theorem 12.1.3](https://karlin.mff.cuni.cz/~krajicek/sec-12-2.pdf#page=1) descends universal computation lemmas from S¹₂(PV). These lemmas contain no premise about e solving SAT. No conservation theorem is applied to the unbounded failure sentence.

Now ∃u Q(z,u) is equivalent in this model to S(e,f(z)). For the forward direction use E to feed a good pair to P(e). Conversely the term decoding the emitted answer via D supplies an actual witness. Negating for universals, every fixed bounded formula has an open equivalent with parameter e by external induction on syntax. This construction gives no universal truth predicate.

Substitute in open polynomial induction, allowing parameters, to get all bounded polynomial induction. For successor induction, if a true value at zero and false value at b occur, repeatedly bisect while preserving opposite endpoints. At unit width freeze. After |b| steps the gap is at most one, giving an adjacent failure of the induction step. This is a polynomial procedure on the open test. Its unconditional universal postcondition descends as before. Hence the model already has full bounded induction with the same Γ and same counterexample. Completeness and inclusion prove the display. In the uniform true base use the true universal compiler and bisection guarantees instead.

## Independent two-sorted proof

For the pure presentations in Z32, L⁺ and L⁻ agree in TV⁰ with complete deterministic traces. [L65b](../results/L/cycle65.md) obtains Eval already there by free-parameter bounded existential conservation. A perfect table yields an internally correct total decision device at every sufficiently large admissible length by unrolling the deadline and checking its output. [Z64a](../results/Z/cycle64.md) verifies the serialization, bounded construction and clock. The gate exponent can be a large fixed constant. PI-68 gives all bounded comprehension in the same domains. Thus TV⁰ and all Vⁱ for i≥1 have the same positive proof question even with common pure premises. For translation use the full domains in Cook–Nguyen Theorem 8.80 as detailed in L65b. The earlier trace-augmented bases retain the premise restrictions of PI-32.

## Consequences

Under P ≠ NP, L is true and soundness excludes a proof of its negation in these ordinary theories. If NoRef₂ holds then [the original witnessing argument](../results/L/logic.md) excludes a PV₁ proof and the comparison carries that nonproof through every bounded level. P ≠ NP ⇒ NoRef₂ remains open. This does not identify bare PV₁ proofs with arbitrary FP selectors, compare proofs of the opposite polarity or reach PA or ZFC.

In countermodels ordinary internal cover lists with the generous widths in Z64b follow by bounded arithmetic counting. Under P(e) a PV term with e as a parameter even returns the least such list by bounded minimization and the witness extraction above. In contrast, under Cof the common true list axioms of PI-85 are equivalent on the pure reduct to all true universal closures of bounded formulas, in the precise expansion sense in Z64c. Internal list construction by itself supplies no external correctness guarantee.
