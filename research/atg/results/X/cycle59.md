# X59 · Native advice by sampling both sides

Cycle 59, X for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1 paper](../../Geometry_and_Independence.tex), [D57](../D/cycle57.md), [L57](../L/cycle57.md), [L58](../L/cycle58.md), [Z57](../Z/cycle57.md), [PI-65–68](../../proofs/execution51.md). Fix rational k>1, unrestricted exact v1 syntax and the same admissibility and clock conventions. No complexity separation is assumed.

## X59a · Bounded truth passes

I checked the PI's bounded elementarity claim via two routes.

* **Constructive finite bound.** For each N either every positive N-word is serviced by a list of at most N+1 accepting descents, or a list of at most w+1 witnessed positives hits every proposed device, w its padded width. D57's half-cover and union bound establish this. In the second case any failed descent yields a genuine fault, using the hardwired witness when the initial answer is rejection. This gives a polynomial finder. Alternatively use L58's hard residual distribution and independent samples, where failure on one fixed F gives a fault by an F-dependent diagnostic. The public search uses no F-dependent witness.
* **Application inside E.** A standard bad smaller m yields a local fault for every proposed solver. Size padding the NP check to N leads to a finder with a common N-polynomial bound when N is in the first case. The pairs with bad m and N large enough can all be handled at once with polynomial advice at N. There are polynomially many m values per N. Thus L58's two-point implication holds. A standard good length already admits a nonuniform correct circuit description. Absence of every local violation is universal, which suffices by PI-65. This proves the asserted flag agreement under Cof and eventual agreement without Cof.

For Z57a the diagram extension is guaranteed by true universal closure. At the cofinal internal points, the finder alternative is excluded, so usable budgets exist cofinally. In the ambient elementary extension the advised search on those budgets is actually correct. A bounded existential over old polynomially bounded names has a witness there whenever true. Use standard bounded Skolem circuits on the input tuple plus extra unary budgets in M, one sufficiently larger budget per fixed syntactic layer. Even if the new budget far exceeds the previous one, padded layout and search are polynomial in the new one. The tuple count at fixed total input length stays polynomial because arity is fixed. Hence a single nonuniform function suffices. The resulting ambient witness is in M, and external induction gives bounded agreement. This proof never assumes that a nonstandard rejection in M initially excludes hidden assignments in the ambient universe.

For Z57b the iterates start at size(x)+2, hence grow at least by squaring. Their union of initial segments contains *every* bounded object over retained parameters, which is needed for absoluteness of complements. The witness requirements for a counterexample are nested; the cut has cofinally many good lengths. Naming the iterate function is safe with its graph bounded by its proposed output. It need not belong to P/poly. Z57c uses the same reasoning with a single polynomial cut and a threshold kept in it. If no long good interval exists, the implication in that criterion can be vacuous and the extended theory inconsistent, in agreement with the equivalence.

For Z57d the padded failure-instance compiler must allow variable lengths, invalid tables and all verifying outputs by the inclusive clock. The original pair syntax allows a fixed witness for invalid codes. A polynomial bound on failure *formula* length bounds the pair polynomially as well, because greatest unary index is at most the formula length. A selector may use a pair outside the original window. Verification is polynomial in the actual combined lengths. I find no need for a polynomial-time construction of the advice in that proof. Finally, an internal universally successful table in E does yield cofinal internal devices for a sufficiently large fixed exponent by unrolling all quadratic steps and the verifier above the table length. This uses general evaluation and the universal nonuniform names. The extension to arbitrary bounded true closures in that countermodel follows by Z57a. No such argument applies to the uniform FP language alone.

## X59b · Improved uniformity of the common advice

The following are equivalent.

1. There is a standard c giving a witnessed failure of length at most (m+2)^c for every valid m-bit table at every m.
2. There is an FP/poly selector on all valid tables.
3. There is a deterministic polynomial-time selector taking a common polynomial-bit auxiliary string at each length m. That string can be generated from 1^m alone by a **zero-error expected polynomial-time randomized algorithm with an NP oracle**. Every possible returned string works simultaneously on every m-bit table. Different returned strings are allowed.

The negation of condition 1 requires an empty window somewhere for each c. A counterexample to the substantive direction would have a single uniform polynomial bound but no such common advice generator. The implications 3 ⇒ 2 ⇒ 1 follow by hardwiring and output size. Here is a direct proof of 1 ⇒ 3.

Fix c. At unary m choose a fixed polynomial admissible N sufficiently large for the Z57d Tseitin instance F_e asserting existence of a bounded failure pair for the input table e. Let U initially contain all valid m-bit tables and V all valid pairs (F,a) with |F|=N and a verifying F. Represent both by fixed widths m and w=O(N), using unique padding and explicit length. For e in U and v=(F,a) in V mark the edge as success if e gives **any** verifying output on F within (N+2)². The edge test is deterministic polynomial time.

Maintain a sampled table list A and a sampled pair list B. The current V consists of pairs solved by none of A. The current U consists of tables succeeding on every pair in B. Both membership tests are polynomial time for polynomial list lengths. Stop when either set is empty, checked by NP. Otherwise independently sample hits from each remaining set by the rule below and append them to their lists.

**One-batch sampler.** For a nonempty P-testable set S of width w, sample independent affine maps over F₂ to j bits, one per j from 1 to w+1. For each j ask simultaneously whether the zero bucket meets S, whether it contains two different members of S, and for each bit whether it contains a member with that bit one. These are NP tests, and recover every singleton exactly. Return all singleton hits, possibly an empty list.

Take j=ceil(log₂(2|S|)). For any fixed x in S, pairwise independence gives probability at least 2^(−j)(1−(|S|−1)2^(−j)) ≥ 1/(8|S|) that x is isolated at this j. To avoid output bias from choosing the first singleton, **append all singleton hits**, using all j. This is a polynomial list. Equivalently retain the first singleton with an extra factor 1/(w+1) by randomizing j order. Below use all hits. Every element has inclusion probability at least 1/(8|S|), with no need to know |S|. The empty-set test and both samplers use one parallel batch per round.

**Expected decrease.** Update both sides even if only one sampler returned hits. If p is the current fraction of successful edges, the expected fraction deleted from V is at least p/8. Indeed the isolation events for different tables at the distinguished j are disjoint, and the average of their solved fractions is p. Similarly the expected fraction deleted from U is at least (1−p)/8. Thus the expected residual product |U||V| contracts by a factor at most 15/16, since it loses at least the larger of the two expected fractions. No count or edge-density estimate is queried. Start below or at 2^(m+w). After 32(m+w+1) rounds the expected product is below 1/2. By integrality at least one set is empty with probability greater than half. Check both, restart from scratch on failure and only return after certification. This is zero error and at most two attempts in expectation. The cutoff is essential to keep the NP instance sizes and the auxiliary string polynomial in every attempt.

**Selector.** If V is empty, run A on F_e. For valid e condition 1 ensures F_e positive, hence a verified solution exists among these trials and projects to a bounded failure pair. If U is empty, the input table misses a pair in B. Return the first such witnessed failure. Its formula may be longer than the window. Invalid e can receive 0. Both cases have the original native deadline on each tested program, with the external selector paying for complete simulations and checks. There are O((m+N)²) sampled records of O(m+N) bits per attempt. All preparation is on 1^m and c only, using polynomially many random bits and oracle calls per attempt. Advice remains of polynomial length.

This also constructs either side of D57a by the same sampler with a candidate circuit in place of e and public verified descending search in place of the native test. The local-fault recovery still uses the stored true witness on rejection.

**Related literature and limits.** [Bshouty, Cleve, Gavaldà, Kannan and Tamon, abstract](https://www.cs.upc.edu/~gavalda/papers/OraclesAndQueries.pdf#page=1) give randomized expected polynomial exact learning with NP and equivalence queries. The argument above is a direct two-sided sampling construction for the native search relation. [Aaronson, §1.2](https://www.scottaaronson.com/papers/subtle.pdf#page=3) discusses parallelizing NP queries in the circuit learning algorithm and a relativization obstacle. It does not resolve this particular advice task. Each round here uses one nonadaptive NP batch, but the next membership tests depend on earlier replies. A single parallel batch for *common advice* remains open in this argument. For one input e only, the same affine isolation batch on its nonempty bounded failure set suffices with constant success, with verification and failure flag. This latter procedure makes queries depending on e. Neither oracle procedure is an FP refuter.

## X59c · Approximate collection

I pass L57a–d. The grid method finds increasing positions in bare V⁰ by bounded minimization in each row. The formula deciding which color is guaranteed correct need not quantify over gate evaluations. Uniform access to all h+1 recovered prefix bits is therefore available before induction. For the nonuniform map the estimate (8e/128)^b < 2^(−2b) holds and 8b ceil(r/b)≤16r for the large cases. Union over the finite 16r-bit colorings after fixing sufficiently many permutations gives true universal advice. For omitted positions the two extraction layers return a set of r+s same-color positions with common coverage flag. All missing is excluded by the order-s bound on omissions standardly, transferred by a universal implication on the particular maps and the legal submission. This uses neither sorting nor implicit bare pigeonhole. Conversely taking r=1, u=n at a sufficiently late point is valid. These conditions scale with every internal a and are distinct from the one-length error theorem.

**Reproduction.** Use python3 -B verify.py --lean from atg for inherited tests. The following small check averages product decrease when sampling one row and one column uniformly. It tests the ideal sampler step and does not establish the oracle construction.

```python
from itertools import product
n=3
count=0
for A in product((0,1),repeat=n*n):
    left=[sum(A[n*i+j] for i in range(n)) for j in range(n)]
    right=[n-sum(A[n*i:n*i+n]) for i in range(n)]
    assert 2*sum(x*y for x in left for y in right)<=n**4
    count+=1
print(count)
```

Expected 512. Test next whether the common advice can be prepared by a single batch or generated uniformly without oracle calls.
