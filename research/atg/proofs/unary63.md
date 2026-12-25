# PI-85–86 · One unary choice for two different proof questions

Cycles 62–64. PI, L and Z. [L63](../results/L/cycle63.md) supplies the model and cut proofs. Work with [PI-65](execution51.md), [PI-78–81](ascent57.md), the exact v1 convention and true universal axioms. No separation is assumed.

## One common class

Fix a sufficiently large standard integer K. At admissible unary N let rows be arbitrary ordered Boolean **search** circuits on N-bit words with at most N^K gates and N answer bits plus a length field. An invalid output loses. A column is a witnessed v1 word of length N with a padded legal assignment. A win means producing some verified answer, independent of the supplied one. The list function H gives at each N either

* a polynomial list of valid rows whose union wins on every column, or
* a polynomial list of valid columns such that every row loses at least once on this list.

The tag is explicit. Off domain give fixed defaults. Choose one common polynomial width large enough for the greedy cover in [D57](../results/D/cycle57.md) and [A64b](../results/A/cycle64.md) with this representation. A cover gives exact SAT search by verification, including rejection on negative words. A hit list and a row cover could both exist. Neither a row cover nor a tag asserts that one row is correct.

Write C for the common true universal open theory of these standard expansions under polynomial-time oracle algorithms with unary queries. Count the entire query, answer and running time. One may restrict to any nonempty collection of legal expansions. All prefixes of H have polynomial size in their unary budget. The true universal guarantees can go beyond the ordinary equations defining the operations.

## PI-85 · Four tests without arbitrary advice flags

Fix any standard rational k in (1,2]. Choose K once to dominate the cost of compiling the verified local descent for a proposed decision device of size N², including field decoding. Unroll the fixed polynomial computation with the device as data. Choose K with strict slack for gates, constants and outputs, ignoring finitely many small lengths. The same proof works for larger fixed upper endpoints by choosing K again.

The four PI-78 tests, bounded agreement of PI-79 and both PI-80 size tests hold in C. The ordinary device predicate remains unchanged. In PI-80 a bound for a formula using H must work simultaneously in every selected standard expansion.

By the universal diagram every M satisfying C embeds into a model of all common first-order truths. Internal correctness at large N forces the cover tag. Otherwise scan the witnessed misses against the compiled descent row. Failure yields a local fault by following a witness after rejection or following accepting children after acceptance. These are polynomial-time operations with common true universal postconditions. Thus the search-circuit version satisfies the precise hypothesis used in [L63a](../results/L/cycle63.md). Apply that proof verbatim from the cofinality of search tags onward. Its prefetch step is essential even for adaptive calls on variable valuations. In particular the first-order ambient truths give external correctness of the search lists. Internal validity in M alone would not give this.

For pure FP formulas [L63b](../results/L/cycle63.md) replaces H by finite prefixes satisfying all required true universal consequences for legal prefixes. Its finite guard proof applies to the new lists by using the same compiled descent. Compare [Z64](../results/Z/cycle64.md) for ordinary internal validity.

## PI-86 · The very same H on native programs

Increase K once more to dominate compilation of every valid m-bit program with m≤N on an arbitrary N-bit word. Use a deterministic universal simulator with (N+2)² updates, actual output length and all verification costs. Its polynomial bound in N includes reading the table in full. Return an invalid length on nonacceptance or excess output. Hardwire e in its circuit. There is no quadratic compiled gate cap.

Then C proves the original total failure sentence with the named uniform run test iff one polynomial failure window works for every valid program. Under a window of exponent c form the PI-81 Tseitin word at a sufficiently large polynomial admissible N≥m for existence of a bounded witnessed miss of the given e. If H(N) covers, project its solution. If it hits, run e on its list and return a witnessed miss. The guarantee of this single algorithm is a common true universal axiom. In the second case the word may exceed the window. Conversely, if the window fails, realize one valid code defeating all standard polynomial bounds by compactness in an elementary extension of any chosen expansion. The polynomial cut through its length containing all bounded objects satisfies C and lacks a witnessing pair.

One can replace C here too by the L63b pure scheme for these search lists. Instantiate its open test with the selector guarantee on every code for which the constructed N fits the prefix. A given e determines an adequate budget before the scheme is used. Conversely the preceding cut satisfies the scheme, since the prefix witness has polynomial size and universal properties descend. This case is an application of the true-consequence clause, not just list validity.

No deterministic FP construction of H is supplied here. [A64b](../results/A/cycle64.md) gives a preparation cost for the smaller program-row matrix of PI-81. Applying it to the circuit matrix charges different widths. No effective axiom set, ordinary PV₁ proof of failure or strict separation of theories follows from these reductions.
