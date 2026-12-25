# PI-99 · What a correctness derivation supplies

PI, Cycles 72–75. Use [Z32a](../results/Z/cycle32.md), [PI-89](induction65.md), [L72](../results/L/cycle72.md) and [A73](../results/A/cycle73.md). The clock is quadratic throughout. The base is bare first-order universal PV₁. All claims compare positive provability. None asserts existence of a refuter.

## A proof-independent test

Let B_d and C_{d,m} be L72b's catalogue formula and its exact propositional translation. For each fixed prefix of d candidate bit recursions, free marked tapes carry their complete computations on one common input E. Each disjunct is “if both tapes are correct, the resulting challenge and trace exhibit a verified failure”. A falsification therefore needs the correct tapes for all candidates, yet no successful candidate.

Some d has all translations tautological iff a standard uniform FP refuter exists. A PV₁ proof forces **polynomial-time generation of extended Frege proofs** for one fixed prefix at all input lengths. This remains one degree per chosen prefix and proof. It is an additional proof obligation beyond truth. Whether it is strictly stronger here is open. [X72](../results/X/cycle72.md) shows why a failure to certify one syntactic implementation cannot suffice.

Add TT, every true deterministic tally check in A73's pure tape presentation or its Z32a translation. Equivalently use true ∀x P(1^|x|) in the PV language for specified deterministic PV tests. In each direction supply the provably correct deterministic tableau for the fixed computation by bit recursion or PV unrolling. Then

    PV₁ + TT proves L₂ iff some d admits uniform extended Frege generation.

[A73c](../results/A/cycle73.md) discharges finitely many tally premises before witnessing, then supplies all relevant deterministic computations on a polynomial rectangle independent of the program bits. For the reverse direction one true deterministic tally assertion certifies the proof generator's syntactic success. V¹ checks a supplied derivation under arbitrary assignments by computing all extension bits and line values in order. This uses the specific checker and translation the theory verifies.

## Tally witnesses instead of deterministic tally checks

Let J consist of every true ∀x∃h A(1^|x|,h) with a specified PV test and a fixed polynomial bound included on h. Let m be the marked bit length of e. Then the following are equivalent.

1. PV₁ + J proves L₂.
2. Some true unary total relation of this kind and PV term b have the **bare PV₁ proof** of A(1^m,h) → W_run(e,b(e,h)) for every valid e and every h.
3. Some PV terms F,R give a standardly positive F(1^m) for every m and a **bare PV₁ proof** on every valid e of

       S₂(e,F(1^m)) → W_run(e,R(e)).

This strengthens the [L68a](../results/L/cycle68.md) analysis to the syntactic setting. A mismatched pair of conditions would falsify the comparison. Standard positivity of F is required externally. It need not have a bare PV proof of positivity.

### The polynomial cut

Use only the finitely many J assertions in a putative proof. For fixed standard p let Legal_p(m,H) be the PV test of a rectangle with one verified witness for each of those relations at every unary size up to (m+2)^p. Use a length field, a fixed polynomial slot bound, and padded defaults. The following implications are universal PV computation facts. A passing rectangle gives a passing cell by projection at every legal index. Projecting a longer rectangle to the smaller bound preserves legality. To see this use the same field values, reframe lengths and copy payloads with the same padding. Check the deterministic loop invariants by length induction on the explicit rectangle and descend the universal conclusions by Buss conservation as in L65a. There is no claim that the base proves existence of the rectangle.

For some p bare PV₁ proves that each legal rectangle at m=|e| implies ∃y W_run(e,y). Otherwise by completeness there are countermodels at arbitrarily large fixed powers. By projection and compactness obtain one model with e, no witnessed failure of e, and legal rectangles at every standard power. Restrict to elements of bit length bounded by some standard power of m+2. Every PV operation preserves this substructure by its fixed provable polynomial length bound. Hence all universal axioms persist. Every displayed rectangle with its fixed polynomial width lies there. At every retained argument length projection supplies the requested h in the substructure. Thus all used J premises hold yet e still has no failure by absoluteness of the open test. This contradicts the putative proof. The argument needs no induction with new choice symbols.

Apply term witnessing to ¬Legal_p ∨ W_run. Test the finitely many answers and keep a passing one. Legal_p is standardly total by finite concatenation. This gives 2. To obtain 3 compile its unary test with the explicit polynomial width as in L65a. The projection of **any** solution of F is legal. On verified success of e, decode its emitted assignment and run b. On failure use an arbitrary default. The compiler, simulator and projection implications are universal and proved in bare PV₁. Finally the assertion that F has an assignment is a true unary J instance with polynomial answer width. Case splitting on S₂ yields a failure in either branch. Invalid e uses 2. This proves 1.

TT is included in J in the sense of consequences by dummy witnesses. If E=E^NP, every J instance has a deterministic unary FP generator by binary bit queries for the first valid assignment with an NP oracle. Encode the unary length and desired output index in binary. The length of this tuple is logarithmic in the unary size, so the equality converts its singly exponential oracle algorithm into a polynomial unary algorithm. The deterministic tally assertion that the generator passes the given test is in TT. Under this extra assumption TT and J have the same consequences here. [PI-98](prefix74.md) records a separate consequence.

Ruling out uniform extended Frege generation for every prefix would suffice for PV₁ nonproof. Ruling out all bare conditional proofs in 3 even with any standardly positive PV family would suffice as well. Neither is a known consequence of P ≠ NP. PI-89 carries the positive proof comparisons separately with each common set of premises.
