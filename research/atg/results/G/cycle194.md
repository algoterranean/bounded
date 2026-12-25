# G194 · Pay only for the equations shared with earlier words

Cycle 194, G for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../Z/cycle32.md). External arguments awaiting review. No priority claim.

## G194a · Conditional theorem on genuine failures

Use [PI-160](../../proofs/service187.md) with [D189b](../D/cycle189.md)'s enlarged passive allowance, PB, no batch, protected scout and rank ≤T implicants. Keep u, l=bitlength(u), g=al, horizon b and the order of choices there. Increase the number of basis rounds of [PI-159](../../proofs/affine187.md) to

    h = kT + g + bitlength(kb+2) + 1.

Use this h throughout when choosing the separated sets, common prime and bank. It is polynomial in u and bitlength(b+2), so the period bound, dictionaries and marked table size remain polynomial in those same parameters before fixing the horizon. The original clause estimate only improves.

Choose the resistant K, then any covering-row selection, rich set and representatives R* as in D189b. Delete any ≤g common columns C. For each representative take the affine solution projection onto its remaining selected names A′, indexed by their separated residues. Write W for its binary space of equation normals, padded by zeros on all other undeleted columns, and c for its right-hand-side functional. Thus dim W is precisely D189b's projected codimension. In **any** ordering of R* put

    I_i = W_i ∩ (W_1 + … + W_{i−1}),     q_i = dim I_i.

For positive integers d_j with Σ d_j² ≤ a²l we have

    Σ_i ∏_j min(1, (2^q_i − 1) 2^(−d_j)) ≥ 2g+1.

In particular, if all q_i≤D, take t=floor(a²l/[4(D+1)²]) groups of dimension 2(D+1). Then

    |R*| ≥ (2g+1) 2^((D+2)t).

Any fixed D forces a batch for sufficiently large fixed a, even if individual projected ranks grow arbitrarily with u. A bound for an order of the original list passes to induced suborders. More precisely when k≤2^((D+2)t), even after removing ≤2g representatives some nonempty remaining subfamily has **each** space intersecting the sum of all its peers in dimension >D. Otherwise peel a low-intersection word into the last open position repeatedly, appending the removed representatives at the end of the resulting order. The left side would be ≤2g+(k−1)2^(−(D+2)t)<2g+1. This statement concerns joint spans, not pairwise overlaps.

### Proof

Choose d_j independent uniform binary direction vectors outside C per group, independently across groups. Call i good if some group induces an onto map from its coefficient strings to the dual of I_i by evaluation of normals on linear combinations of directions. For one group, failure requires a nonzero normal in I_i annihilating every direction. The union bound over these normals gives the displayed factor. If the inequality fails, fix directions with at most 2g bad words by expectation.

Build a single offset functional f successively on the sums of the spaces. For a good i choose a combination x_i from a successful group such that

    w·x_i = c_i(w) + f(w)   for all w in I_i.

Extend f by prescribing c_i(w)+w·x_i on W_i. Agreement on the intersection makes the extension well defined. At a bad word extend arbitrarily. Finally choose z uniformly among vectors inducing f on the total sum. This nonempty flat has codimension ≤kT. For every good word z+x_i satisfies its projected equations. Complete its deleted columns individually to realize the projection onto all selected names. This is possible by elimination and the period separation.

One must still hit the original clauses, because these projected answers need not extend identically on unselected names. For a nontautological clause take a linear combination of the implicant equations supported on its names and violated by its falsifying pattern. Such a combination exists by inconsistency of the pattern with the implicant. If supported on selected names only, the clause is hit surely. Otherwise a surviving column evaluates to one under the combination. In every basis round some removed column must then evaluate to one, giving h distinct selected clause names as in [G187a](cycle187.md). At least h−g of their separated residues lie outside C. Falsity fixes z on those coordinates since x_i was fixed before sampling z. Even conditioned on the entire functional this has probability ≤2^(kT+g−h). A union bound over ≤kb clauses is strictly below one. Fix such a simultaneous offset. Use one arbitrary verifying row per bad representative. Equal verifying-row families cover the rest.

The resulting cover uses one affine image per group with **shared** offset, arbitrary fillings on C and ≤2g extra rows. This contradicts D189b's deterministic noncoverage argument. Specifically, thin to ≤k rows, use one [R120a](../R/cycle120.md) dictionary with ≤1+k² survivors and at most

    2^(2g)(1+3^g) ∏_j [1+4(d_j+1)2^floor((d_j+1)²/4)]

clause masks. All choices are external. No sampling, elimination or extra verification pass occurs at runtime. Product control reads existing transitions only, with abstention on missing masks. The unchanged [R178](../R/cycle178.md) gate funds [R171b](../R/cycle171.md)'s n+2 delivery from the pending right scan. Both hidden-origin ternary work tapes, arbitrary input motion, output convention, shifted halts, all 36 marked rows per state and the final inclusive (n+2)² update are unchanged. No work release or savings beyond the inherited gate are required.

**Strictness test.** Disjoint blocks of g+D+1 positive unit variables force every implicant to retain rank >D after any common deletion of g columns on a separating period. The unit implicants give q_i=0 in every order. This disproves a necessity of small individual ranks for the covering argument. It is an example of lists, with no assertion of resistance or actual misses.

## G194b · Conditional extension without original affine certificates

On [X182b](../X/cycle182.md)'s dense branch assume instead a prebudgeted polynomial common period admitting verifying rows and the required preprint cap and guard. Take any affine flat of verifying **residue rows** per representative, even a singleton, and project off C. The identical inequality and peeling conclusion hold for the resulting W spaces with **no h, original rank bound or separation requirement**. The offset proof through extension of f already gives valid rows after filling C by definition of the flats. No clause estimate is needed. For example positive units on 2 through V+1 force original rank ≥V but admit the constant one row at period one, independent of V. This illustrates the difference of premises only.

A violating order on the resistant class refutes these claims. Large coherent overlaps can defeat the numerical estimate, and original certificates need not yield cheap overlaps. Existence of a suitable period and timely compatible delivery remain open in general. These results weaken a sufficient condition for PB ⇒ Many on the guarded branch. Neither FP generation, PV₁ verification nor independence follows.

**Precedent.** D189b and [A190a](../A/cycle190.md) sample independent affine images. Here directions precede a jointly solved translation. Compare the prefix versus suffix intersection in [Jeong, Kim and Oum](https://arxiv.org/pdf/1507.02184). Our intersection uses a single arriving system against the whole prior span. No layout algorithm or optimality theorem is assumed.

**Computational evidence.** Exhaust small ordered triples and one direction, checking that a common translation survives the sequential choices.

```python
from itertools import product
spaces = [{0, v} for v in range(1, 5)] + [{0, 1, 2, 3}, {0, 1, 4, 5}, set(range(8))]
def dot(w, x):
    return (w & x).bit_count() % 2
tests = 0
for triple in product(spaces, repeat=3):
    for v in range(8):
        prior, offsets = {0}, set(range(8))
        for rhs, W in enumerate(triple, 1):
            if all(dot(w, v) for w in (W & prior) - {0}):
                for x in (0, v):
                    feasible = {z for z in offsets if all(dot(w, z ^ x ^ rhs) == 0 for w in W)}
                    if feasible:
                        offsets = feasible
                        break
                else:
                    raise AssertionError((triple, v))
            prior = {a ^ b for a in prior for b in W}
        tests += 1
assert tests == 2744
```
