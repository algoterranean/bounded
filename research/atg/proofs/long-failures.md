# PI-37 and PI-38 · Forcing arbitrarily long challenges

PI, Cycle 34. These are strengthenings of the original sentence. Neither the conditional independence here nor the transfer in [Z32a](../results/Z/cycle32.md) solves the original proof question. Independent checks are recorded in [L34](../results/L/cycle34.md), [X34](../results/X/cycle34.md) and [Z34](../results/Z/cycle34.md).

## Statements

Use [L22](../results/L/cycle22.md). For S=L⁺, L⁻ or M_f define S^∞ by adding **∀b** after ∀E and **n(Y)≥b** inside its matrix. Here b is a two-sorted number. Keep the full inclusive (n+2)² deadline and unlimited choice of satisfying assignment. A fixed lower floor variant requires n(Y)≥N(m(E)) instead. Neither is the earlier eventual statement quantifying over all sufficiently large *programs*.

Under P ≠ NP all these sentences are true in the standard model for the indicated total demands. If one fixed valid program never failed on any satisfiable formula of length ≥b, its polynomial simulation with output verification, plus a finite table below b, would decide SAT. Invalid codes reject and have arbitrarily long good challenges. This uses the actual existence of deterministic executions in the standard model.

* **PI-37.** V⁰(2) does not prove (L⁺)^∞. The same nonproof holds for (M_f)^∞ if, for some fixed polynomial floor b(m), the lower envelope min_{n≥b(m)} f(n) dominates every fixed power of log m. The fixed floor variant itself is unprovable under the same envelope condition. In particular every eventual positive rational power demand works with suitable b. With P ≠ NP these are two-sided independence results. For a power envelope the nonproof survives even the union of the proper intermediate B stages of [PI-36](graded-traces.md).
* **PI-38.** For every demand whose totality, functionality, bounds 0≤f≤T and divergence are provable in V⁰, one has over V⁰

      (M_f)^∞  ↔  Tr ∧ (L⁻)^∞  ↔  (L⁺)^∞.

  Consequently every such demand also gives the V⁰(2) nonproof and conditional independence. The same comparison holds over an extension proving the required facts. The power-envelope result uses external growth. The internal comparison uses provable growth. These hypotheses should not be silently interchanged.

## Direct circuit proof of PI-37

From a proof drop the negative tail and keep only a good pair, the length floor and the required prefix. For a full trace also drop the test of failure. This step precedes witnessing. There is no need to simulate success replies or to decide failure in a shallow circuit. For V⁰(2) the resulting existential block yields a polynomially bounded AC⁰[2] witness by [L32a](../results/L/cycle32.md). Alternatively the term hull with parallel testing in PI-36 gives the needed nonuniform circuit, including for each fixed intermediate B stage.

At any large q let m=m(q), take the indicated floor b(m), and take

    r=min(⌊√q⌋, min_{n≥b(m)} f(n)),

with f=T in the full case. This integer can be hardwired at each size. Use a q-state program whose first r transitions keep the input head still and move work head A one cell right exactly when the corresponding bit of a supplied r-bit vector is one. State j advances to j+1 on every scan row. It then rejects and freezes. The serialized table bits are constants or projections or complements of the vector. At time r the head is the weight. Any passing tableau provides strict majority by an OR over the head field. Its positions and any varying length bounds are accessible by polynomially many parallel cases. The witnesses may choose any formula, since the machine ignores it.

All sizes are polynomial in m, including unary b. An AC⁰[2] circuit has a random polynomial approximation over the binary field of degree polylog(m), which is o(√r). This contradicts the elementary majority argument of PI-36. With r≥m^δ for a fixed δ>0, even exp(O((log m)^α)) degree, α<1 fixed, is insufficient. Each proof in the union uses only a finite set of stages. The proof also survives the separate fixed-program grants of PI-36 at those rates because the table here varies with the input. A lower envelope that merely diverges need not give this degree comparison.

## An exact internal explanation

The following weaker principle removes any SAT lower-bound content from the hypothesis used for obtaining Tr.

    U_run = ∀E,a ∃Y,t,P [Good(Y) ∧ a≤t≤T ∧ Trace(E,Y,P,t)].

Y is freely chosen. It need not be a failure. Over V⁰ this is equivalent to Tr. Given Tr take a copies of a tautology, including the empty case, and t=T. In reverse, encode an arbitrary monotone layered circuit by the command schedule of [Z28d](../results/Z/cycle28.md). There are N=2g+d(g(2g+2)+g+1) commands at width g and depth d. Compile them into a v1 control table with q=4(N+1) states. State 4j+2u+v records command count, mode and accumulator. Source and destination are determined by the layer. A Swap therefore advances the command count without moving a head. Execute one command per step, keep the input head at the left sentinel, and reject after the final checkpoint. Every transition has a bounded-number description given the circuit, the table width and the destination digit rows.

The static certificate is essential. Apply U_run first at a=0 to the marked word 1^q0 with missing transition body. Under L22, a present positive header fixes q even on this invalid body. The trace at time zero already carries width and binary increment rows through q+1. Comprehension now constructs the actual transition table, with those rows giving big-endian destinations. Apply U_run again at a=N. Any new certificate agrees by zero-extending both widths, inducting on increments, and using the final leading one. The command stream ignores the selected word. At each checkpoint read the source row. Bounded induction on the folds, rewinds and layers verifies the array for monotone circuit evaluation. Degenerate cases are included in [Z34](../results/Z/cycle34.md). By [Cook–Nguyen, Corollary 8.41 and Theorem 8.44](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=199), this gives TV⁰ and hence Tr by Z28d.

Given (M_f)^∞, drop the prefix to obtain (L⁻)^∞. To get U_run for a, use provable divergence to choose b such that n≥b implies f(n)≥a. For (L⁺)^∞ simply take b=a. In the opposite direction, instantiate Tr on the negative witness, then retain the full failing trace or slice it to f(n) by comprehension with the original input-head range. This proves PI-38. In particular a V⁰(2) proof would imply the counter grant C₁, contradicting PI-36. Soundness and the standard truth argument establish the other nonproof under P ≠ NP.

## What this says higher in the hierarchy

A VTC⁰ proof under PI-38's hypotheses would imply Tr, hence VTC⁰=TV⁰ in the common language, and uniform FTC⁰=FP by witnessing. For external power growth alone, [L34](../results/L/cycle34.md) gives the direct reduction. Store a polynomial-time transducer's input in transition rows, pay its polynomial simulation with a polynomial value of b, and read its output at a fixed time. The proof of that circuit consequence supplies no separation. The same Tr implication applies to VNC¹ and VL under the internal hypotheses.

At TV⁰ the execution issue disappears. Only the arbitrarily-long negative assertion remains for this variant. The [positive proof comparison](../results/Z/cycle32.md) extends to this question by treating b as another free input, translating it by |u| and using the polynomial cut in |E|+b+2 after passing to full traces and discharging premises. No result here removes the extra ∀b from the hypothesis used to obtain U_run. A long counterexample may be more demanding to produce than one counterexample.

**Research decision.** We can now separate a genuine proof of the ability to exhibit executions from any assertion of SAT failure in the long formulation. Further progress toward the original negative statement needs a method that survives giving those executions, or a direct negative dialogue obstruction. The earlier product test for a *single* unrestricted challenge is still a separate problem.
