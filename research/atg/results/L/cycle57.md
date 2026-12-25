# L57 · Approximate collection suffices for arbitrary execution

Cycle 57, L for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex), [PI-62–64](../../proofs/aggregation50.md), [PI-68](../../proofs/execution51.md), [PI-77](../../proofs/correction56.md). Use original v1, ordered gates and the same gate cap for Point and Cof, e.g. n². No complexity premise.

Define Weak(n,D,r) for 1≤r≤n. Every represented list of n words of length n in fixed order admits a prediction string of n bits with no represented tuple of r distinct entry indices all witnessing errors. Check each mistake by individual evaluation. Inc requires refuting tuples to be increasing. Rows may repeat.

* **L57a.** Over bare V⁰, Cof plus Eval is equivalent to the following. For each a≥1 there are admissible n and D with Point(n,D) and an r with ar²≤n and Inc(n,D,r).
* **L57b.** Over T₀ and the true universal parity expansion one can replace ar²≤n and Inc by ar≤n and Weak.
* **L57c.** In the same expansions even u positions of the predictor's choice suffice if a(r+n−u)≤n. Mistakes are witnessed on distinct submission ordinals in any order.

Negating each right side gives a single a for which every eligible Point device has an adverse list at all allowed dimensions. A countermodel to the substantive direction would satisfy that right side while lacking Eval. Conversely Eval and Cof supply full bitmaps by PI-62, so take r=1 and u=n. The ratios must dominate every internal a.

## L57a · Ordered extraction in bare arithmetic

Given any internal Boolean circuit with h gates and specified inputs take the h+1 prefix queries of PI-62. Choose a above h+1 and the common polynomial bound for their padded v1 compilation. Obtain n,D,r. Form a represented list with r² successive copies of each query, filling unused rows by dummy words.

In each block view the prediction bits as r consecutive rows of width r. A row of all zeros gives r increasing zero positions. Otherwise choose the first one in each row by bounded minimization obtaining r increasing one positions. The color and positions are given by bounded-number tests. The color must be correct because these r positions represent identical words, evaluations exist uniquely and a contrary value refutes the submission. The formula for the color gives the entire bitmap by comprehension. Prefix zero succeeds and a witness for any successful prefix extends one step. Bounded induction on the recovered bits gives Eval.

## L57b · Linear overhead for arbitrary order

For every r a nonuniform AC⁰ map returns r distinct equal-colored positions in every binary word of length 16r. For sufficiently large r put b=ceil(4 log₂(4r))≤r and t=ceil(r/b). Fix a coloring. Some color occupies at least half of the positions. Partition the first 8bt≤16r places of a random permutation into t groups of 8b. If any fixed group contains fewer than b copies of that color then some set of 7b places in it avoid the color. Each such event has probability at most 2^(−7b) by sampling without replacement. The union bound per group is at most

    binom(8b,b) 2^(−7b) ≤ (8e/128)^b ≤ 2^(−2b).

Thus failure in any group has probability below 1/2. Use 16r+1 independent permutations and a union over 2^(16r) colorings. Fix one successful family for each r. Test each permutation and both colors in parallel. Each group fits a polynomial-size truth table returning the first b positions of the color or an invalid flag. Take the first pair passing all groups and concatenate the positions, truncating at r. Small standard r use tables. Advice and wires are polynomial in r with fixed depth. The output guarantee is true universal with bounded-number checks. T₀ validates it even at nonstandard r. No such advice is presumed in bare V⁰(2).

Choose a above 16(h+1) and the v1 layout bound. Repeat each prefix query 16r times and apply the map to the predictions on its block. The reported color is correct by Weak. The recovered bits again give Eval.

## L57c · Omitted addresses

Choose a above 256(h+1) and the layout bound. Set s=n−u and repeat each query 256(r+s) times. Assign default zero to uncovered positions. First extract 16(r+s) positions of one color. Apply the same extractor to their binary coverage flags with parameter r+s. The resulting color must be covered since s<r+s and only s positions are missing in the entire list standardly. Truncate to the first r and use parallel lookup of submission ordinals. This entire implication from a legal submission to r distinct covered positions of one color is true universal on shallow names with bounded checks. Hence it holds in T₀. An incorrect color would supply the prohibited refutation. No sorting of selected positions is assumed.

## L57d · Audit

PI-68 passes. Choose an outer SAT length after fixing the complete inner circuit and before any input valuation. Eval supplies internal Tseitin witnesses even for the deep circuit. Copying the resulting circuit per numerical index and evaluating all copies suffices for bounded comprehension. Existence of a prefix of a witness rectangle is itself bounded, so its bitmap proves simultaneous choice by ordinary induction. There is no polynomial bound claimed on the sizes of successive circuits in the initial parameters.

Hence L57a–c yield every fixed pure bounded comprehension scheme. Duplicated lists cost n² raw bits and bounded overhead. New advice in L57b,c is charged to the language. The proof needs no algorithm for finding error tuples. Fixed-address arbitrary-order correction at one length for genuine SAT labels remains open in the bare bases. Test whether increasing tuples admit subquadratic repetition in V⁰.

From atg run python3 -B verify.py --lean for inherited controls. This diagnostic for the grid step prints 530.

```python
from itertools import product
count=0
for r in range(1,4):
    for x in product(range(2),repeat=r*r):
        rows=[list(range(i*r,(i+1)*r)) for i in range(r)]
        out=next((row for row in rows if all(x[j]==0 for j in row)),None)
        if out is None:
            out=[next(j for j in row if x[j]) for row in rows]
        assert len(out)==r and out==sorted(set(out)) and len({x[j] for j in out})==1
        count+=1
print(count)
```
