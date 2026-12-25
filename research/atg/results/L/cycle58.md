# L58 · Paired pointwise correctness forces genuine good-length flags

Cycle 58, L for PI, D and X. Independent audit of D57 and strengthening of [PI-65–68](../../proofs/execution51.md). [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1 paper](../../Geometry_and_Independence.tex). No separation premise. Use fixed rational k>1 and admissible lengths. E denotes T₀ + Eval. Write P(m) for the existence of a pointwise internally correct total SAT circuit at cap m^k. Write G(m) for the old nonuniform AC⁰ unary flag for standard existence of such a circuit. Take both false off admissible lengths. In models, G refers to that named function. It is not an external test of nonstandard numbers.

## L58a · Audit of the joint finder dichotomy

There are fixed polynomials p,q such that for every admissible m,N with N≥p(m), if m is bad standardly, then min(r_k(m),r_k(N))≤q(N). Negation would give counterexample pairs for every choice of p,q. Here r_k denotes PI-66's nonuniform circuit size to find a local fault in every allowed candidate of that length, infinite if some device has none.

Choose d large enough that the following diagnostic on candidate D at N costs ≤N^d, uniformly over standard satisfiable F at N and a fixed witness b. Try to recover a solution by the deterministic accepting descent of PI-65, verifying the proposed solution before returning. If acceptance fails to yield a solution, the descent returns a fault. In case of rejection, follow the hardwired b to return a fault instead. The diagnostic may return a default when the solution succeeds. In particular **the public solution algorithm does not use b**. The witness b occurs solely in the analysis of the success probability for this F.

For sufficiently large C, if r_k(N)>N^C, the PI-66 residue argument at d and e=2 gives a distribution on valid candidates where every size-N^d diagnostic finds a fault with probability below N^(−2). The distribution is chosen before F. Thus public descent succeeds with probability above 1−N^(−2) on each fixed positive F. Draw N independent candidates. The chance that any positive F is missed is at most 2^N N^(−2N)<1. Hardwire a successful sample and OR the verified successes of the public algorithm. Standard unsatisfiable and malformed words cannot yield a verified solution. This gives a nonuniform SAT circuit at length N of size bounded by a single polynomial in N, with an optional witness output.

For bad m each valid candidate at length m has a local fault. The predicate that a given bit prefix extends to a fault for the given candidate is NP by PI-65's local polynomial test. A fixed verifier unrolled with its input data and free extension bits has size polynomial in m. The [PI-63](../../proofs/aggregation50.md) rectangular syntax and trailing units map it to an exact N-bit v1 SAT instance for all N≥p(m), for a sufficiently large polynomial p. At each bit ask about extension by zero and take one if that test fails. Unrolling m copies gives a fault, with total size polynomial in N. Thus r_k(m)≤q(N) on this branch. Take q large enough also to cover N^C and choose p absorbing all finite starting thresholds. This proves the dichotomy. No simulation is asserted within the native clock.

## L58b · An internal transfer stronger than the external consistency tests

E proves both

    ∀m   G(m) → P(m),
    ∀m,N   N≥p(m) ∧ P(m) ∧ P(N) → G(m).

A model with a missing flagged point or a pair of sufficiently separated points falsifying the second conclusion would refute the theorem.

For the first implication, at each flagged standard length choose a correct device by nonuniform advice. Its validity and absence of every individual local fault are true universal tests in the P/poly expansion. Apply PI-65 in E.

For the second, at unary budget N choose advice for every m with p(m)≤N, including a flag and description of one size-q(N) fault finder on one side of each admissible pair with G(m)=0. The number of such pairs per N is polynomial. Use dummy entries elsewhere. For every two candidate descriptions the assertion that the selected side's output is a local fault on that side, guarded by validity, lengths and bad flag, is a true universal implication. Its functions are nonuniform polynomial-size by L58a. Apply PI-65, evaluate the selected finder and contradict pointwise correctness of its side. The argument does not use a negative internal answer at N as evidence of standard unsatisfiability. Such a shortcut would presuppose the missing internal witness.

Consequently E+Cof proves ∀m [P(m)↔G(m)] by choosing a sufficiently late point for each m. E alone proves eventual agreement. If Cof fails, beyond the cutoff both predicates are absent by the first implication. Thus any assertion invariant under bounded changes of the point set can use the advice flag instead. As one example, over E the assertion that P holds at all sufficiently large admissible lengths in any prescribed old numerical class is equivalent to the corresponding assertion for G. For classes defined by old shallow numerical tests, provability of this eventual assertion agrees with its standard truth by the true universal flag test and soundness.

## L58c · Consequences for E

Cof is consistent precisely when good lengths are unbounded standardly. U is consistent precisely when good lengths contain arbitrarily late full admissible parts of [a,a^j] for every fixed j. Necessity follows internally. If good lengths are bounded, or there is a fixed polynomial gap test always finding a bad flag above a threshold, these are true universal bounded tests. Sufficiency for Cof is immediate standardly. For U take a polynomial cut in an elementary extension through a good interval dominating every standard power of its lower endpoint. Retain all strings of retained lengths. The old polynomially bounded names stay in the cut, Eval is preserved, and G implies P there. See [Z40](../Z/cycle40.md). In particular E proves eventual absence precisely for eventual standard absence, and infinitely many failures precisely for polynomial density of bad lengths. The other two rows of PI-67 are unchanged. No standard determination at exponent two or unprovability transfer to bare V⁰ plus Eval follows.

From atg run python3 -B verify.py --lean for local checks. These results are analytical. A next test is whether the two-length theorem survives a weakening of the nonuniform advice grant. The residue extraction uses separate nonuniform circuits for arbitrary satisfiable F and separate fixed samples at N. Standard unary flags are also nonuniform.
