# PI-78–81 · Standard truth after granting execution

Cycles 57–59. PI, D, L, Z and X. Proofs use [edition 11](execution51.md), [D57](../results/D/cycle57.md), [L58](../results/L/cycle58.md), [Z57](../results/Z/cycle57.md) and [X59](../results/X/cycle59.md). Use original v1, admissible lengths divisible by three and fixed rational k>1. T₀ has nonuniform AC⁰ names and their true universal theory. Eval grants complete individual evaluations for every represented ordered Boolean circuit. E=T₀+Eval expands on the same domains to the true universal P/poly theory by PI-65. Bounded formulas may quantify over strings of polynomially bounded length and numbers of polynomially bounded unary size. There is no uniformity assumption on advice.

## PI-78 · Eliminate the joint finder condition

Let P(n) assert existence of an internally correct total SAT decision circuit with at most floor(n^k) gates. Let G(n) be the unary advice flag for actual existence in the standard structure. Both are false off the admissible lengths. Call standard flagged lengths good, and the other admissible lengths bad. Write Cof for cofinal P, U for eventual P, T for ¬Cof and I for ¬U. Density means meeting every sufficiently late [a,a^d] for some fixed d.

| Sentence | E proves it exactly when |
|---|---|
| T | All sufficiently large admissible lengths are bad |
| Cof | Good lengths are polynomially dense |
| U | All sufficiently large admissible lengths are good |
| I | Bad lengths are polynomially dense |

**Proof.** At a standard N each valid device D uses the PI-65 self-reduction to try to find an actual solution on any satisfiable word. A successful trial requires verification. Failure given a witness yields a local violation in polynomial time, by following that witness after rejection or following accepting children after acceptance.

Use the covering argument attributed to Krajíček in [Pich, pp. 16–17, Proposition 4.4](https://www2.karlin.mff.cuni.cz/~pich/clbaapal.pdf#page=17). Select a candidate covering at least half of the remaining satisfiable words until exhaustion or until none exists. Exhaustion takes at most N+1 choices. Trying the list gives exact polynomial-size SAT search at N. Otherwise, if w is the padded device width, w+1 independent residual samples hit every device with a miss for some choice of samples, by a union bound over 2^w descriptions. Hardwire each sample with one true witness. This gives a polynomial-size local finder at N. Empty sets and malformed devices require no success.

One fixed polynomial p suffices so that whenever m is bad and N≥p(m), there is a polynomial-in-N finder either at N or at m. In the search branch compile the polynomial check for a local violation of a proposed m-device into a v1 formula. Use free bits for the word, constants for circuit data and enough unary names for every variable. Choose p to dominate the quadratic serialization in gate count with room for 8- and 11-token fillers. An actual violation exists for every candidate because m is bad. Exact SAT search at N supplies it. This uses the standard search circuit obtained by covering. An internally correct candidate at N could be missing standard witnesses.

Use advice at the pair of unary lengths to choose the finder and its branch. The conditional guarantee on two proposed devices is a true universal open implication in the P/poly expansion. Thus E proves

    P(m) ∧ P(N) ∧ N≥p(m) ⇒ G(m).

Conversely G(m) implies P(m) by a named correct device and absence of local violations, using PI-65. With Cof this gives agreement everywhere. Without Cof both predicates are eventually absent. The eventual rows follow by the true universal flag tests and soundness. For either color, density supplies polynomial advice giving a reporting length above any proposed bound. If density fails, take an elementary extension with an infinite a missing that color on [a,a^d] for every standard d. Its polynomial cut through a with all strings of retained lengths is bounded-absolute and closed under all named operations. In that cut P agrees with G and the cofinal assertion for that color fails. This proves both cofinal rows.

E+Cof is consistent iff the good set is unbounded. E+U is consistent iff for every d there are arbitrarily late [a,a^d] containing no admissible bad length. This evaluates PI-66 for v1 up to these ordinary standard questions. The abstract oracle example L54b still applies in its own scope.

**Consequence.** A true T cannot be independent over E. T is independent there exactly if there are arbitrarily late good lengths but they fail polynomial density. In that case T is false standardly. Similarly U is independent iff bad lengths are unbounded and fail polynomial density. We have no classification of actual quadratic good lengths. The transfer uses all true nonuniform universal axioms. Neither bare V⁰ plus Eval nor PV₁ is being identified with E.

## PI-79 · Bounded elementarity

Every P/poly expansion as above of a model of E+Cof embeds in an elementary extension of the standard P/poly structure, with agreement on every bounded formula on retained parameters. In particular the theory proves every true universal closure of a bounded formula in this language. This strengthens PI-68 in the nonuniform setting.

The universal diagram gives the embedding by compactness. Flag the exact-search branch of the cover as usable at each N, choosing one branch if both work. Cof forces cofinally many usable lengths because a finder contradicts Point. Fix a bounded formula and a parameter bound. At a sequence of sufficiently fast growing usable lengths compute truth and bounded witnesses from the inside out. Compile each inner circuit for all valuations of remaining variables. Each existential becomes an exact SAT search at the next length, using a tagged bounded witness, fixed signs and exact padding. Complement handles universal steps. A standard fixed power gap per step suffices because every stage is polynomial in its latest unary budget. At fixed arity polynomially many budget tuples fit in the advice for the total input size. Thus one P/poly name returns a witness for every eligible tuple whenever it exists in the standard structure.

This guaranteed search property holds in its elementary extension. Its output on parameters and suitable lengths from the submodel belongs to the submodel by closure. Induction on bounded formulas gives agreement. No algorithm for finding the large lengths is assumed. See [Z57a](../results/Z/cycle57.md) for the details and conservative bounded-graph extensions.

## PI-80 · Unbounded existential consequences

Use a bounded P/poly matrix φ(x,y) and tuple sizes given by addition. Under standard cofinal goodness, let H(a) be the least good length ≥a². Then E+Cof proves ∀x∃y φ iff for some standard t every standard x admits y of size ≤H iterated t times on size(x)+2. Guard by any sufficiently spaced t-term good chain and use PI-79. For necessity a counterexample through all standard iterates gives by compactness a cut closed under named operations with Cof and no such y.

For E+U the condition is instead that some fixed d≥2 works for all standard a,x. Set b=a+size(x)+2. If every admissible n in [a,b^d] is good, require a witness of size ≤b^d. Use the internal floor as a for sufficiency. Simultaneous failures give a polynomial cut through b for necessity. Full proofs and the status of H in the expanded language appear in [Z57b,c](../results/Z/cycle57.md). These conditional descriptions impose no density on unbounded sets.

## PI-81 · What advice buys on the original challenge

For the native two-tape search problem with inclusive (|F|+2)² clock, the following are equivalent.

1. There is a fixed c such that every valid e has some witnessed failure y of length ≤(|e|+2)^c.
2. One FP/poly selector finds a genuine witnessed failure on every valid e.
3. The nonuniform theory with the execution grant of PI-30N proves the indicated original failure sentence. In E one can equivalently use the formula with named polynomial-time success test.
4. The theory of all true universal closures of bounded formulas proves the string sentence L₂, in the presentation of PB.

**Proof of 1⇒2.** Fix m and make a v1 Tseitin word F_e at a common admissible length N polynomial in m+2 which asks for existence of a legal bounded pair y witnessing failure for code e. The relation includes code validation, exact assignment length, output verification and deterministic deadline. Use a length tag for y. Include every variable and pad as above. Any solution projects to an actual legal pair. For valid e there is a solution by hypothesis.

Run the cover argument on positive N-words using length-m valid programs as rows and verified success as the covering relation. In the first branch a list of ≤N+1 programs finds an assignment on F_e. Return its projection. In the second branch a list of ≤m+1 witnessed words hits every length-m program with a miss. Simulate the actual program on the list, accepting any legal output as success. Return the first missed word with its supplied witness. This challenge may exceed the original window, but still has polynomial length. Empty valid lengths can be skipped. Invalid codes receive 0. The advice and selector time are polynomial, with all choices made at length m before receiving e.

The converse follows by the output bound. The other equivalences follow from [PI-30N](trace-totality.md), PI-65, and the polynomial cut argument of §03 of the paper. For E a true universal selector guarantee suffices. Conversely its full P/poly expansion permits ordinary finite term witnessing. [X59b](../results/X/cycle59.md) shows how to prepare common advice on unary m in zero-error expected polynomial time with an NP oracle. The construction samples both sides of the coverage matrix until one list succeeds.

If the polynomial bound fails, NoRef₂ follows outright. If it holds, the open issue for NoRef₂ is whether the nonuniform advice can be dispensed with. P ≠ NP guarantees individual standard failures. It has not supplied a polynomial bound or ruled one out. No uniform selector or PV₁ independence is established here.
