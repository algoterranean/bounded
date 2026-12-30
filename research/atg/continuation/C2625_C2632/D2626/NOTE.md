# C2626 — actual paid NAND truth-table prefix and the count/model boundary

Oliveira 5.3 asks for an unconditional obstruction to PV₁-provable
correctness of a polynomial-time SAT solver. Standard truth under
P≠NP is not that obstruction. Oliveira's survey, Thm. 5.16
(https://arxiv.org/html/2504.04416v1), supplies the relevant dWPHP
route. A fixed circuit truth-table prefix evaluator is the paid map
one should analyze; counting alone establishes truth, not unprovability.

The new formed Code4 prefixCode takes (t,n,g,c), where |t| is the
paid table-prefix length L, |n| is input count N, |g| is gate count G,
and c is the packed consecutive two-parent NAND source. Each parent
uses w = size(N+G) bits, not N+G bits; code size 2Gw is logarithmic
overhead over gate count. Inputs occupy wire indices 0..N−1, gates
append to N+j, and the final wire is returned (zero when there are
no wires). On legal source rows, each parent index is smaller than
N+j, and the update is exactly NAND of two existing bits. The total
formed evaluator also assigns deterministic outputs to malformed code,
which can only enlarge the range considered by counting. Actual
state width is N+G bits; every step is a capped historical Code
notation-recursion step paid by the given clocks, never a recursion
of length 2^N. A length-L prefix is produced by L such evaluations on
binary assignments j=0,...,L−1 and paid by |t|. For distinct assignments
require L≤2^N (otherwise the same low N bits repeat); the count
statement holds without that side condition. In the usual fixed-k
size scaling, G=N^k and L=N^(k+1), the code cap exponent
2G size(N+G) is strictly below L for large N. Standard conversion
of fixed fan-in basis into NAND uses constant gate-factor overhead
and does not alter this asymptotic stretch.

Counting theorem: for L>2G size(N+G), there exists y<2^L outside
the range of *all* c<2^(2G size(N+G)); since the domain counts even
invalid code descriptions, the same omission holds for legal ones.
This is an actual finite map of formed-code outputs, not a rank
bound or an assumption that an arbitrary abstract map is range-hard.

Coordinate selector: if the paid L(m) is polynomial in seed m and
stretch holds each coordinate, choose such an omitted y(m), with
bit length bounded by L(m); no effective selection is inferred.
Thus a full length cut containing arbitrary polynomial-bit strings
cannot furnish surjectivity of this paid map under that stretch.
The existing ROOT2431 fullNumericAdvice hull does NOT have arbitrary
polynomial-bit strings: its advice values are polynomial in numerical
magnitude only, and formed code closure need not represent y(m).
A poly-size *formed output menu* known to contain an omitted output
would allow selection by small numeric advice, but the required menu
is not supplied by counting. This remains a proof-specific or
non-full-model problem.

Controls: 6,050 actual legal packed NAND evaluator comparisons to
independent list evaluator, 200 truth-prefix computations, and
enumeration of all 64 fixed-width descriptions (including malformed)
in a 5-input/1-gate/8-prefix instance with 7 distinct prefixes and
an omitted word. These are finite controls for actual codecs, not
evidence for the complexity premise or proof independence.

## Checked cut-model endpoint

CutBlock2626.actual_cut_not_surj uses the historical actual U, BNum,
Retained, ofRetained, and cutCode_seq (no surrogate model). For retained
t,n,g and U-large stretch, selects an actual retained y (via the existing
retained_size_le theorem) and proves every retained circuit description
sequence c with U-large domain cap has cutCode prefixCode at t,n,g,c
different from y. This is genuine non-surjectivity in the full binary
length cut, not bare PV₁ provability, not the desired surjective model,
and not an obstruction to a non-full proof-sensitive hull. It also
does not rely on P≠NP.

All four modules successfully compiled under Lean 4.26.0 with historical
and exact archived predecessors. 14 principal printed audits (4
circuit,5 prefix,4 count/semantics,1 cut), no sorryAx or extra axioms.
The finite ordinal/cardinality proof counts actual code outputs. The
ordinary historical cutoff is represented by coordinate bound in the
last theorem; a proof of equivalence to Oliveira's exact named syntax
and arbitrary proof-transport not supplied here.
