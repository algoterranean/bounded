# PI-103 · Which extra unary assertions permit randomized refutation?

PI, Cycles 78–79. Compare [PI-99](catalogue75.md), [L78c,d](../results/L/cycle78.md), [A79](../results/A/cycle79.md) and [D79](../results/D/cycle79.md). The target is the original fixed L₂ and W is W_run in [Z32a](../results/Z/cycle32.md). All methods here retain the inclusive (n+2)² clock. T is bare universal PV₁. U is the true universal FP theory. A variable of length zero and malformed inputs use the earlier defaults. All assertions below are external comparisons of **positive provability**.

Let K consist of the true unary axioms

    ∀x ∃h of width b(s) ∀z A(1^s,h,z),   s=|x|.

Use a PV test A with a specified polynomial width cap on z, ignoring longer challenges. Use a polynomially bounded PV-computable b with provable length bound, and fields allowing leading zeros. Let D be the subcollection where at every standard s at least 1/(s+2)^c of the 2^b(s) candidate strings pass for every z, for a constant c per axiom. The fraction is an **external** admission criterion. The axiom itself only says some h works. D contains U up to provable recoding, by dummy h and bounded challenges of all widths.

## The comparison

For either T or U as base, the following are equivalent.

1. Adding D proves L₂.
2. A randomized worst-case polynomial-time algorithm, on every valid e, returns a W-witness with probability at least 2/3.
3. For some polynomial-time procedure and polynomial seed width, at each m all but a 2^−(m+2) fraction of seeds work simultaneously on **every** marked m-bit program.
4. The proof in item 1 needs only one axiom with the density in item 3.

A mismatch falsifies the theorem. This does not supply a randomized algorithm. With the extra true unary NP totality axioms J, replace 2 and 3 by the following relaxation. There is one FP word F_m SAT-positive at every standard m. Require the randomized refuter only on valid e that actually succeed within the clock on F_m. In 4 retain J. The choice of F_m precedes e and the randomness.

**Extract and repair.** Use a finite proof. [L78c](../results/L/cycle78.md) gives a polynomial p and two PV terms. Given e and one proposed answer in each cell (i,s) through p(m+2), the terms either supply a valid failure or expose one particular cell and an actual z on which it fails. This is the substantive use of the derivation. The cut and witnessing argument there also works with J cells, which have no adversarial variable. After compiling their polynomial rectangle to F_m, any verified output on F_m supplies a legal J rectangle by the universal projection of [PI-99](catalogue75.md). Simulate that one word to get the rectangle. Without J omit this step.

Let N be the number of D cells, at most a fixed polynomial in m+2. If N=0 one call suffices. Let 1/P lower bound every cell's legal fraction using the largest used degree and the largest queried size. Give each cell an independent stack of t=ceil(P log_e(3N))+1 fresh uniform strings, rounded up further if desired to avoid real arithmetic, e.g. take t=3NP+1 with integral P. Start at each top and discard only the currently exposed bad candidate. The probability any stack has no legal member is at most N exp(−t/P) < 1/3. Otherwise no legal member is ever discarded. At most Nt corrections and one final call suffice even if the choice of cell is adaptive. On exhaustion return a default. Total work, including rebuilding the polynomial rectangular input, is polynomial. The verifier tests the chosen word and actual answer each time. It needs no membership test for legal advice.

**Amplify in the other direction.** Repeat independently 2m+4 times with the same entire block of random bits used for every program of length m. Select the first genuine failure on each input. At most 2^m programs are tested in the external union bound, so the fraction of globally bad seeds is at most 2^m 3^−(2m+4) ≤ 2^−(m+2). This is not an enumeration in the algorithm. An individual challenge z now specifies just one marked program. Take A to assert W for the output of this deterministic seeded selector on z, with the relevant guards. This single axiom proves L₂ directly. In the J version condition A on success on F_m. If e fails there, the unary assignment premise for F_m gives a witnessed failure. The conditional assertion and that one premise suffice.

Thus the density can be required exponentially close to one. The endpoints already have distinct interpretations. Width O(log(s+2)) in K gives exactly ordinary deterministic refutation by L78, while all of K gives the polynomial horizon PB of [PI-81](ascent57.md). No strict inclusion of these three proof classes on L₂ has been proved.

## The place of the counting principle

[D79a](../results/D/cycle79.md) and [PI-89](induction65.md) give an important control. Adding ordinary APC₁ to T, or its counting axioms to U, leaves positive L₂ provability unchanged. A derivation in bounded arithmetic that **some** seed of a specified polynomial-time proposal succeeds on every input, with the existential inside the input quantifier, therefore suffices for a provably correct deterministic refuter in the corresponding universal base. The extracted refuter need not find a successful seed of the original procedure.

Here is a sufficient semantic condition stronger than a cardinality bound. On every input e of length m let an FP decoder on b(m)−1 bits cover all bad b(m)-bit seeds via a polynomial-time encoder on those seeds, b(m)≥1. Universal correctness of round trips on bad seeds is an axiom of U. In any countermodel of L₂ all seeds are bad at a perfect program. The decoder then contradicts the surjective weak pigeonhole principle in that model. Thus an ordinary FP refuter exists. The same holds for a bare proof if the round-trip implication is proved in bounded arithmetic. D79c examines simultaneous failures of proposed encoders. A short description whose existence is only asserted is a different premise.

**Provenance.** Prior project sections 84 and 298 in doc/plan/tensor_pv1 treat conservation and a length filter for EF proofs. Neither estimates the cost of replacing a falsified cell. The probability amplification is standard. The new step within this investigation combines the correction proof with externally dense unary assertions. Compare the Wilkie witnessing discussion in [Buss et al., pp. 2–4](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Ti2indep/fragments.pdf#page=4). D is a semantic collection, not an alternative definition of APC₁. No literature priority is asserted.

Check [finite controls](../experiments/repair78.py) for arbitrary correction order. For the remaining proof obligation, either derive a contradiction to every bare proof under P ≠ NP or remove a specified semantic admission requirement. P ≠ NP alone has not supplied either conclusion.
