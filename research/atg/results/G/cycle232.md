# G232 · Product-factored residual competitors with a charged input probe

Cycle 232, G for PI and independent review. Proposed paper proof in the actual demand-one PI-170 descent, not semantic minimality. Dependencies [PI-170](../../proofs/activity224.md), [A229b](../A/cycle229.md), [D228](../D/cycle228.md), [X225](../X/cycle225.md). Original v1: 36 rows/live state, two ternary tape scans, four input symbols (including sentinels), hidden origins, inclusive square deadline, arbitrary verifying answers. No separation premise and no independence claim.

## G232a · A factored obstruction to shared read-and-print trees

Suppose PI-170 returns live incumbent v with q states and common unary horizon b (or its monotone local-bound form). Give a nonempty set S of s noninitial states, integer probe depth d>=1, tail cap l>=0, and a fixed sequence of d input moves each chosen L,R,stay. Put M=2^(l+1)-1, the number of binary strings of length <=l. Require

    (2^l-2)_+ + sum_{h=1}^d M^(4^h) <= 9(s-1).

For l=0 require additionally 4^d <= 9(s-1) (otherwise the explicit coordinate table would be superpolynomial in the input for d presented in binary); equivalently use unary d and enforce 4^d polynomially bounded. Supply an optional first emitted bit c_j in {empty,0,1} for each incoming row j. These choices are frozen for this diagnostic. Then a deterministic polynomial algorithm supplies either an actual witnessed error of e or one incoming row j, one d-symbol observation u, and **at most M distinct successes** of both v and e through b (or B(v)) whose first entry into S is via j and whose observation after the prescribed moves is u. For each word w let t be the entry-update number, P the strictly pre-entry output, and T=Q(|w|). No single tail z of length <=l simultaneously satisfies on all these words

    Verify(w, P c_j z) = true,
    d + max(1, |z|) <= T-t+1.

The observation u is computed from the actual input-head position before the entering update, not the incumbent's future path. All pre-entry transition actions are identical; the hypothetical new moves use the native stalled-wall convention. For fixed s, the same bound is valid for arbitrary supplied S; no simultaneous enumeration of subsets is asserted.

### Construction: actual earlier competitors

The dictionary is of all labeled full 4-ary observation trees of depth h=1,...,d, leaves labeled by tails z of length <=l. There are M^(4^h) possibilities at height h. Also allocate a separate code for every nonempty suffix of length strictly less than l (2^l-2 when l>=1, none when l=0). Use one new state and a pair of scanned work trits as each dictionary code, giving capacity nine codes per state. All work movements within this decoder are stationary. A code of height h>1 reads the current input symbol, writes the code of its child, performs the next prescribed input movement and continues, emitting nothing. Height determines the prescribed movement index, since every root has height d. Height-one nodes select their leaf from the current input read, emit its first bit and accept for a one-bit tail, silently accept for an empty tail, or write the residual suffix code and continue. Suffix codes emit their first bit and move to the shorter suffix's code or accept. The actions for a suffix are identical on all four input symbols. Unused scan rows have the fixed rejecting default.

Assign to each incoming transition independently any full tree of depth d. Replace that row by the action emitting c_j, taking the first prescribed input move, writing the chosen root's two trits and staying on both work heads. Delete S and add the shared dictionary (at most s-1 states), renumbering all live/halting destinations. The total state count strictly decreases, so rank strictly decreases irrespective of remaining fields. The entry action replaces, not precedes, the original entering update. For a successful v-run avoiding S the new table w agrees throughout. Otherwise the new run agrees exactly up to entry. From t through acceptance it consumes exactly d+max(1,|z|) updates; in particular the d-th read is at t+d. It emits c_j z in that interval. Both original work cells may be destroyed; the decoder never needs them again. This construction needs no head origin observation, tape restoration, uncharged state setup, increment of the clock, or assumption about which satisfying assignment is output.

### Tensor-product elimination

Fix the row j. A residual relation for a test w with observation u is a subset A_w of the M possible tails, specified by the two displayed tests. A tree f is feasible for w iff f(u) is in A_w. Hence its feasibility indicator over the M^(4^d) candidate trees is exactly

    I_w(f) = 1_{A_w}(f(u)) * product_{u' != u} 1(f(u')).

Under the product decomposition indexed by the observations this is a decomposable tensor (rank <=1 over any field). The intersection of any number of such constraints is still a Cartesian product of coordinate sets. No oracle for arbitrary rank or geometric lower bound is used; this is an exact independent-coordinate invariant of the *constructed competitors*. The procedure maintains sets of surviving tails for every pair (j,u), initially all M. Choose arbitrary one survivor from every coordinate and construct the corresponding earlier competitor w above. Invoke the actual PI-170 comparison with w. Unless it yields a genuine e miss, obtain a success of v missed by w and test e on it. If e fails, return that miss. Otherwise the word's v trace enters S, and its specific coordinate (j,u) excludes the currently chosen tail by the exact time/verification equivalence. Delete every tail failing either displayed condition at that coordinate. Every iteration deletes at least one surviving item. Stop on an empty coordinate and retain only the tests causing deletions there. Such a list has at most M distinct words: a repeated deterministic word for the same coordinate cannot cause a second deletion. There are at most 36q*4^d*M comparison calls. Even though the admissible per-row trees number M^(4^d), the test list does not need to enumerate that product. The whole dictionary can itself be enumerated polynomially by the stated state bound. A monotone local-bound version uses the unchanged incumbent at every call. All open checks are bounded trace, length, compiler, verification, and explicit set updates, as in PI-170/A229; no internal universal soundness of arbitrary SAT solvers is needed. If needed, separate T-verification should be independently checked using their conservation argument.

### Consequence, limitations, and falsifiers

For fixed d and large s one may take l roughly (log_2 s)/4^d (up to additive constants), yielding a single observation class obstructing a much larger set of branch-specific output assignments than the coordinate certificate size. Even if every one of several zero-probe tail tests admits a separate response after a read, this stronger obstruction survives exactly the supplied read schedule and tail budget, unless an exact clock obstruction is responsible. For l=0 the model is degenerate: all leaves empty, and this is only a clock/output-prefix test. For l>=1 the capacity condition implies 4^d <= log_M(9s), yielding polynomial descriptor and enumeration bounds.

There are two genuinely distinct failure mechanisms inside an empty coordinate: incompatible residual acceptance sets, or no tail meeting the remaining time on some recorded successful run. A late successful run of v may have only enough remaining updates to print its answer; the d silent updates consume necessary slack. Conditioning on supplied slack making all tested verifying tails timely recovers the pure incompatibility statement. Thus this result neither asserts unrestricted branching-program state lower bounds nor casts the rank-one factorization as an invariant of arbitrary adaptive computation. A machine reading arbitrary directions based on data, keeping old work cells, or emitting during probes can escape this family. The next useful target is to combine a branching test with actual existing emitted bits, protecting exact timing by simultaneous emission, or demonstrate a time-tight incumbent where no such prefix progress is possible. An incorrect count, missing row renumbering, unpaid deadline, or failure on any supplied valid region/materialized witness falsifies the theorem.

Prior-work check: A229b explicitly offers only fixed tails and points to bounded branching as its next question; PI-164/PI-165/PI-166 and D180 use different repair/guard hypotheses. Parent docs 44_BOOLEAN_OUTPUTS and 329_SIGNED_PREFIXES discuss externally supplied ordered branching programs and product path counts, not the actual ranked earlier-competitor elimination against all branch-specific residual answers and exact clock above. No literature-priority claim; this is a finite combinatorial extension of existing program-specific descent, not a breakthrough on NoRef2.

## Control (finite diagnostics only)

For a toy alphabet and tail list, verify that arbitrary collections of single-coordinate feasibility constraints factor exactly, and that monotone deletion retains at most M witnesses per coordinate. This is not a proof of machine realization.

```python
from itertools import product
from random import Random
rng = Random(232)
M, N = 3, 4
functions = list(product(range(M), repeat=N))
for k in range(1000):
    constraints = [(rng.randrange(N), {x for x in range(M) if rng.randrange(2)})
                   for _ in range(rng.randrange(10))]
    allowed = [set(range(M)) for _ in range(N)]
    counts = [0]*N
    for i, subset in constraints:
        new = allowed[i] & subset
        counts[i] += int(new != allowed[i])
        allowed[i] = new
    actual = {f for f in functions if all(f[i] in a for i,a in constraints)}
    assert actual == set(product(*allowed))
    assert max(counts) <= M
print("G232: 1000 factored constraint systems")
```
