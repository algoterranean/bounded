# X68 · Dynamic layouts, interfaces and tally witnesses

Cycle 68, X. Reviews and extensions for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) §§1–3 and 115–127. Review of [E67](../E/cycle67.md), [L68](../L/cycle68.md) and the relevant dependencies. No change of verifier or native machine. Use no complexity assumption except the stated E=NE in the final conditional result.

## X68a · Independent reconstruction of E67a–d

I obtain the asserted joint evaluation in the true universal nonuniform AC⁰ expansion and its parity counterpart. Keep m=a², Eval on ηm gates and inputs with any fixed standard η>0, polynomially many probes, standard constants in all linear bounds, and the supplied certificates. A counterexample must meet those representation hypotheses and omit a joint vector. This is a result on represented ordered circuits, without a native simulation claim.

**Masks.** For each fixed threshold t the thinning probability produces an OR with mean 1−2^(−k/t). At k≤(1−1/(32h))t the mean is ≤1/2−(ln 2)/(64h), by exp(x)≥1+x. Thus b=Ch in the first amplification suffices for some standard C, giving the promised constants independently of U. Taking b'=ceil(10h) at the next step, the high-side failure is below exp(−U⁹) eventually, while low-side success is ≤U^(−30). The final independent AND of U² repetitions makes the union bound over all masks valid. No exact threshold decision inside the gap is needed to obtain the asserted relative estimates, including at k=0.

The interval construction can take empty splits equal, and its path denominators are nonzero for every selected leaf. The product distortion is ≥(1−2δ)^h≥1−2δh≥7/8. Neighboring selected left endpoints thus differ by more than 1/(2B), and the last is strictly below one. All h fractions and their common numerator and denominator have polylogarithmic bit budgets. [Hesse, Allender and Barrington, Theorem 5.1, p. 12](https://people.cs.rutgers.edu/~allender/papers/division.pdf#page=12) does give FO on such inputs for iterated multiplication and division. In the displaced product trick the constant coefficient 1 is below the radix, and terms of degree ≥2 affect no extracted digit, irrespective of their carries. These checks suffice for an injection with holes. Requiring an exact consecutive list would be a different task.

**Path solver.** The labels of the c-free forest lie in a smaller alphabet. The local monoid for the nonunit c contains c and omits the old identity. Multiplication on links between successive occurrences is well-defined since (xc)y=x(cy), independent of either representation. In particular (cuc)∘(cvc)=cucvc. The intervening product u has already been obtained on the c-free forest, and identity in the reduced forest contributes one c, exactly right for one occurrence. Empty original paths have the old identity. The subproblems strictly decrease in the indicated lexicographic order. Group cancellation is on the left for downward ordered products. No unbounded sequence of evaluation requests is implicit for a fixed finite monoid.

**Tree decompositions.** Baseline table gluing uses the connected occurrence condition. Localizing every input predicate to a separate leaf can use a fixed number of copies per bag since the chosen constraints assigned to it have different gate outputs in that bag. At a unary step all unchanged siblings keep their baseline values. For upward transfers store function composition with the upper map acting last. The edge whose upper endpoint is a retained fork is excluded from each child transfer. Both changed children then enter the actual fork evaluation. On t>0 marked leaves there are t−1 forks, so the total budget is linear. Sorting by the existing reversed node order before allocating mask slots preserves gate dependencies.

**Sparse sharing.** If every reachable non-source has one or two reached incoming pins, the sum of reached outdegrees is |R|−t+f, counting repeated pins and writing f for the two-pin gates. This remains true for dead ends. The upper bound |R| plus charged excess proves the claimed bound on f. On the chain above the last kept ancestor of an affected pin each vertex has a unique affected predecessor. Every intermediate vertex in the reachability interval belongs to this chain by backward uniqueness. Hence a sensitivity AND is correct there. At a two-pin gate one must recompute both differences jointly. For instance two copies of one changed bit feeding XOR can give no change even though each individual sensitivity is one. E67d uses the joint rule.

All large layouts use shallow circuits for selection, matching, endpoint and certificate checks. Each use of deep evaluation consumes only O(m) binary gates and is available in a constant number of slices by [X61b](cycle61.md). Standard correctness can be stated as universal comparisons on supplied certificates, intermediate evaluations, and a separate nominated probe vector. Hence it transfers without requiring simultaneous existence of all individual vectors at the outset.

## X68b · An acyclic system of components

Proposed strengthening. Under the same grant take any represented acyclic collection of single-output binary circuits of constant bounded treewidth in a supplied component order. The total size and total decomposition size are O(m). Give each component E67c's decomposition with a **root-first noncrossing order** as below. An input leaf may test a baseline bit subject to the probe, or the result of an earlier component. For polynomially many probes assume

    total changed external leaf incidences
    + number of probes × number of intercomponent input occurrences = O(m).

The first term counts an affected leaf separately for each probe, the second charges every incoming port on every probe whether changed or unchanged. Use a represented injection to a linear budget if the bound does not follow from the structural promises. Then the joint output bitmap exists, even for all components. A falsifier must have all the listed certificates and lack one such joint bitmap. A bounded-width decomposition of the whole DAG is unnecessary.

**Ancestry.** In parent-before-child order, join all roots to one artificial least vertex. Require no two edges (p,j),(q,k) with p<q<j<k. This is checked shallowly. For u≤v, vertex u is an ancestor of v including equality exactly if there is no edge (p,j) with p<u<j≤v. Indeed if the path to v skips u, it contains such an edge. If the path passes u, a forbidden edge would either end on the path with a conflicting parent, or cross a path edge from a vertex ≥u to a vertex >j. This supplies the full ancestry relation in AC⁰ on the given order. Ordinary DFS preorder has the promise. Merely parent-before-child order does not, as edges (0,1),(0,2),(1,3) show. A supplied permutation with this property works as well.

**Evaluation.** First evaluate the entire baseline once to obtain all intercomponent bit values. Then compute all baseline decomposition tables and path transfers together on the disjoint forest, using E67b's fixed number of evaluations. For each component and probe retain every incoming port leaf, every affected ordinary leaf and their forks as in E67c. A retained port leaf computes its new predicate from the corresponding earlier component result *at the same probe*. A component with no retained leaf has baseline output. For each nonempty component-probe pair add a constant-size block to convert the top table to the answer. The number of these additional blocks is at most the number of marks. Component order first and local child-before-parent order next, with the extra top block last for its component, give a fixed topological listing of all potential pairs. Allocate the active pairs by E67a. Even when the upstream bit happens not to change, the marked port is legitimate. Induction over components followed by the tree proof validates all answers. This is one further O(m)-gate evaluation for the entire collection, independent of the number of components.

For example split an ordered DAG at every vertex with fanout at least two, replacing each outgoing occurrence by a port. Total port count is at most twice total excess fanout. The remaining components are formula trees, ordered by the original topological positions of their output gates. A DFS order for each cut tree gives a constant-width decomposition by taking the gate and its children as a bag at each vertex. Thus O(a) excess fanout with O(a) single-coordinate flips needs only the cut-forest orders in place of full DAG transitive closure. The orders are additional data unless otherwise derivable. The result does not construct them for arbitrary topological inputs.

## X68c · Tally advice and simultaneous obstruction lengths

[L68a](../L/cycle68.md) passes. In the compactness direction, even a query index depending on e and earlier oracle answers stays within the same polynomial length bound. The chosen universal axioms ensure term closure, with legal internal arguments and witnesses. Cover by finitely many terms follows before any substitution of finite arrays. Standard legal arrays need only extend to standard choices outside their range, and the array verifier is independent of e. In the single-word direction successful acceptance supplies an arbitrary legal array by projection. A miss on that word needs a separate witness, obtained by the tally axiom. The universal implication only invokes the FP attempt on the success branch. It is essential that the formula need not be the challenge returned on that branch. Invalid codes are covered by the empty good pair. The bounded induction comparison follows from [PI-89](../../proofs/induction65.md).

L68b also passes. A common divisor argument suffices even for composite moduli. If no d≤2s isolates the whole small cell, their lcm divides the product of the differences. For each prime p, the exponent in the middle binomial coefficient is a sum over powers p^j≤2s of terms each at most one, hence at most the exponent in that lcm. The binomial lower bound contradicts the product estimate. Binary query indices have logarithmic length and the actual test has the required NE bound. Bitwise existential answers need not agree on one string in a nonsingleton cell, so final verification remains necessary.

**Sharpening under E=NE.** Suppose NoRef₂ and a pair F,R as in L68a. For every fixed polynomial bound and every fixed polynomially indexed family of FP cells, there are infinitely many lengths m with both an actual m-bit valid code missed by R and **no** nonempty cell of the stated small size among verifying assignments of F(1^m). Otherwise try R and on its failure apply the deterministic recovery of L68b to F(1^m). Whenever a small cell exists, use the recovered assignment with that word, which the code must miss by contraposition. At finitely many exceptional lengths hardwire one assignment per length. This violates NoRef₂. Any fixed finite list of families and bounds can be tested jointly by taking their disjoint union and maximum bound. No conclusion assumes E=NE follows from P≠NP.

## Reproduction

The [E67](../E/cycle67.md) and [L68](../L/cycle68.md) controls reproduced 256, 15309 and 6884. Run the following Python 3.10+ test for the ancestry rule, expecting 2055 ordered forests. Run `python3 -B verify.py --lean` from atg for the integrated controls. These are local checks only.

```python
from itertools import product
def ancestors(par, v):
    s = {v}
    while v:
        v=par[v]
        s.add(v)
    return s
checked=0
for n in range(1,9):
    for p in product(*(range(j) for j in range(1,n+1))):
        par=(0,)+p
        if any(par[j]<par[k]<j<k for j in range(1,n+1) for k in range(j+1,n+1)):
            continue
        for v in range(1,n+1):
            assert ancestors(par,v) == {u for u in range(v+1) if not any(par[j]<u for j in range(u+1,v+1))}
        checked+=1
print("DFS",checked)
```

Next test whether the component port charge can be restricted to ports with a changed value before the global evaluation has been obtained. Doing that by assuming the answers in the layout would be circular. Neither the exact square, unqualified fixed-fraction grant on general DAGs, nor the original selector problem follows.
