# PI-77 · How many errors must a submission be able to hide?

Cycle 56, PI, G, L and X. We use [PI-76](compact55.md), [X55b](../results/X/cycle55.md), [G55b](../results/G/cycle55.md), [G56](../results/G/cycle56.md) and [L56](../results/L/cycle56.md). X independently checked both arguments, including initial preservation of the validity flags and the order of quantifiers over tuples. The conclusions supersede the proposed status in G55.

## The exact question

For 1≤r≤u≤m≤n, given m represented rows and a total internally correct decision circuit at n, ask for a representation of u distinct addresses with one proposed bit each. Require that **no represented tuple of r distinct entry indices witnesses r mistakes**. At each index the individual evaluation disagrees with the corresponding proposed bit. There is no joint string of evaluations in the definition. A variant requires the tuple to be increasing. Another prescribes the addresses and order. Keep the length floor fixed and standard.

For example use m=u=n and n² gates. At r=ceil(√n) the statement is independent over V⁰(2), even in its true universal nonuniform parity expansion. At r=ceil(n/100) it is a theorem of bare V⁰ for freely chosen addresses and also for prescribed addresses if the tuples must be increasing. The two statements measure refutations that can be exhibited inside the model. Neither asserts a numerical lower bound on external Hamming distance in a nonstandard model.

## Negative direction

Use the budgets and parameter conventions of PI-75–76. It suffices that arbitrarily large admissible standard instances of the dimension guard have n/log f=o(u) and r=o(u) along the same sequence. For a fixed dimension function impose its intended values at the designated length by shallow numerical tests, or supply the bounded certificates and use a universal guard on them. No computation of such parameters on arbitrary nonstandard inputs is needed. In particular integer roots and fixed rational bounds can be specified by clearing powers.

For a fixed submission term and fixed guesses for earlier parameters, patching as in X55b bounds the probability of at most u/4 wrong labels by

    2^{−(1−H₂(1/4))u + O(m/log n + log n)}.

Indeed a fixed XOR mask in submission order corrects those errors at cost at most 2^{H₂(1/4)u} choices. The remaining rows are covered by the universal family from PI-76. The constants do not depend on which mask is used. All maps have fixed depth in the random list data at frozen banks.

For large u we have r≤u/8. Fix ceil((u+1)8^r) tuples hitting every error set of size ≥u/4 with at least one tuple contained in that set. Sampling r positions without replacement hits with probability ≥8^(−r). Independent trials miss with probability ≤exp(−u−1), enough for a union over all subsets. Sort the tuples externally. For each ground submission add a fresh tuple generator chosen from this family if the submission is valid, default otherwise. Use the ground construction of PI-71. At the choice and all later edits protect the format flag and the single guard that all nominated entries disagree with the fixed standard target. At fixed generator data this guard is shallow by parallel comparisons. At each actual test retain also its range condition and normalized query starting at the edit installing that call. The standard target is used in this analysis only.

Each finite fragment has constant many guesses costing O(r+log u) bits each. These and the O(n/log f) density expenditure per edit are o(u). Hence positive surviving mass remains. Include a test for each ground numerical term as a possible tuple coordinate, including later terms. Each test requires individual disagreement in range. Compactness and the term hull give one model where every valid submission has an increasing refutation. No sorting algorithm is invoked there. Standard concatenation proves truth in the standard model. The same counterexample refutes the prescribed-address version.

## Positive direction

Fix a standard t and assume tr≥u. Start with zeros on the first u positions. If there is a refutation, flip exactly its r entries by bounded-number comprehension. Each changed label is now correct by uniqueness. Later refutations are disjoint from all earlier ones. This is a finite proof with t case splits, with no induction involving the target predicate. If a stage has no refutation we are done. Otherwise concatenate the t corrected batches and truncate to u pairs. Each address appears at most once and every new label is correct. This uses the freedom to submit the addresses in any order. It does not require that an injection onto a subset of the first u positions exhaust those positions. No joint evaluations or method to find a refutation is assumed.

For fixed addresses use t+1 rounds. With increasing tuples the number of entries before j in each tuple is the first ordinal at which its entry is ≥j, default r. At each successor at most one of these fixed many cutoffs rises, by one. Bounded induction proves their sum ≤j, contradicting (t+1)r>u at j=u. For arbitrary-order tuples the true universal expansion instead excludes the represented injection of (t+1)r positions into u directly.

As [L56b](../results/L/cycle56.md) shows, the latter argument has an exact limit for an arbitrary predicate outside all schemes. If no fixed K gives a provable injection exclusion for the guard, compactness supplies one countable model with infinitely many disjoint represented r-tuples. Against its j-th submission interpret the predicate oppositely on tuple j. This leaves all old axioms intact. Conversely the K-round argument uses precisely that exclusion. SAT labels have additional structure, so the bare fixed-address arbitrary-order case for actual deciders remains open.

## Scope

The two directions give a threshold in the stated large-u regime. For any fixed standard fraction use a provable dimension guard tr≥u in the bare base. In true universal expansions, an eventual such bound on shallow guards can also be internalized with the standard finite exceptions handled separately. The proof does not settle the small-u endpoint or cofinal device existence. The small control in [controls51](../experiments/controls51.py) only checks updates.
