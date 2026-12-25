# Actual variable-input circuit composition and finite-field checks (sixth pass)

Pinned Lean 4.26.0 and official Mathlib cache; complete axiom reports
BOUNDED_CIRCUIT_COMPOSITION_AXIOMS.txt and FINITE_FIELD_CHECKS_AXIOMS.txt.
All actual sources compiled clean, no proof escape. These are supporting
kernels of the actual resource-specific hull program, not yet a proof
of any full manuscript separation.

**BoundedCircuitComposition.lean.** Exact unbounded-fanin finite gate-tree
substitution, semantic preservation, depth addition, shared fan-in
bound. Recursive finite caseMux enumerates each actual bounded numeric
input 0..B, using explicit tag gates, with checked depth and fan-in
including every branch, not one guessed branch only. Canonical string
length is now actually derived from padded bit queries: empty case or true
last bit, and no later true bit within full charged B. Every canonical
string of length ≤B has exactly the corresponding tag. Formula locality
accounts for finite free variable contexts and ignored defaults. Variable
formula, least selector (default zero), and padded comprehension bit
circuits are exact under these tags, with checked uniform syntax-dependent
depth and explicit symbolic fan-in bound from the charged B and target
value w. Canonical trimming of comprehension array does not change bits
(previous CanonicalStrings.trim_bit); the new circuit computes padded
bits rather than materializes trim. Actual numerical one-hot words
replicate a zeros and a true bit at a; augmented source tuple provides
strings first and numeric one-hot words next. The composedFormula,
composedSelector and composedComp theorems substitute actual prior gate
circuits over a shared source world into exactly those slots and prove the
result, with no externally supplied variable length advice. There are
explicit semantic hypotheses on those prior circuits for actual input
worlds; an admissible circuit family must choose them from scale and
syntax, not from actual realized input. The literal nodeCount includes all
children and repeated subtrees; node_bound proves ≤(fan+1)^(depth+1).
This closes much of the bounded-operator compilation gap (ordinary
polynomial magnitude bounds, fixed finite term composition). It does not
yet define the full countable resource-enumerated term grammar with trace
grant operations, construct its actual closed submodel and hard sequence,
or prove global circuit lower bounds. To obtain subpower/prime hulls need
actual those extra gate shape/cost rules plus target omission.

**FiniteFieldChecks.lean.** For field F finite, input vector represented
as a nonzero chosen pivot b and n arbitrary tail entries, coefficient
sample = head plus n tail coefficients. The exact fiber for any chosen
linear form value has a bijection with n unconstrained tail entries,
inverse determines head by field division. Repeated r independent
linear checks give product fiber, no independence probability assumed.
For prime p, exact failed wide-OR evaluation has (p^n)^r coefficient
arrays, and multiplying by p^r gives total cardinal of sampled arrays,
hence failure proportion p^-r. Actual explicit Mathlib MvPolynomial
linear form and product OR polynomial over Fp, evaluated at pivot and
tail, implements testOR exactly and degree ≤r(p−1); true all-zero
checks give zero and any nonzero check gives one. The failing event
theorem assumes the input has nonzero pivot b; an arbitrary nonzero
vector can be relabeled to the pivot position (ordinary fact, no
permutation transport theorem added here). Zero input all tests zero.
Not yet union-bound composition over arbitrary circuits or final
Smolensky lower bound for opposite-prime residues.
