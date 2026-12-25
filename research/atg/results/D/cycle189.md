# D189 · Sample entire affine spaces on the resistant words

D for PI and X, Cycle 189. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive square, every satisfying assignment allowed. External paper arguments. No priority claim.

## D189a · Independent audit of PI-159 and the single-row estimate

I pass [PI-159](../../proofs/affine187.md) and [G187a,b](../G/cycle187.md). A smaller extremal fixing bound, a larger number of preprinted bits without the [A167b](../A/cycle167.md) batch or a failure of the probability estimate would refute my audit. For a falsifying pattern on the variables of a nontautological clause, elimination gives a violated linear combination supported there. If a nonzero coordinate j of this combination survives the h basis removals, its column can be offset in each removed basis. In every offset at least one basis member lies in the combination's support by evaluation against the same combination. Restricted to the assigned clause coordinates the h corresponding kernel vectors have nonempty disjoint supports. Thus the projected uniform solution hits the clause except with probability at most 2^(−h). With no such j the hit is certain. Adding one true name per unhit clause proves the upper bound including the floor. The disjoint parity blocks of two neighboring sizes use (t+j)2^h clauses and force t(h+1)+j fixed names in PI-159's notation. The edge cases follow from units or the empty conjunction.

Take h=bitlength(b+2)+1 and let A_F denote the union of removed bases. Its solution projection has codimension δ_F=rank H_F−rank H_F[outside A_F]. Every forced position is in A_F since its unit vector in the row space forces membership in the first basis. Each is an independent projected equation. Thus at most δ_F bits are printed before the first physical wall on the scout, since these are actual pre-wall emissions of e and an inconsistent alternative gives a batch. One period ρ separating the union of all A_F suffices even if other names collide. A uniform ρ-row verifies F with probability at least 2^(−δ_F)(1−s_F/2^h), where s_F counts its nontautological clauses. Indeed a hit on every such clause by the restricted pattern alone suffices. For s_F≤b the parenthetical factor exceeds 1/2.

For a resistant rich set R as below, if deleting 2g rows is allowed, any g trial rows must leave >g words uncovered. Otherwise add ≤g witnesses and delete all rows. Thus independent trials give Σ_{F∈R}(1−2^(−δ_F−1))^g ≥ g+1. The maximum-δ exponential corollary uses 1−x≤exp(−x). One must set the doubled allowance before choosing the horizon.

I also pass the protected-branch dispatch and counting argument in [PI-160](../../proofs/service187.md) using [A181b](../A/cycle181.md) as input. A live static key at the wall and first-visit eligibility at p suffice even on unlisted positive words. In particular D+2DC≤n on the long branch, leaving the claimed reserve by the difference of squares. All short patches lie outside the scout. Matching descriptor sets fix all truths on ρ-rows including those chosen only after classification. They also fix all growth descriptors because repeated signed residues contribute nothing. Choosing safe options on other keys cannot newly activate an earlier losing dispatch when optional masks are combined, provided missing lookups abstain and mandatory passive service remains separate. Hence a sound passive offer on each hard prefix class suffices for a contradiction. This does not constrain one K across different banks. For δ≤d₀ fixed, any fixed integer a>2^(d₀+1) ln 2 makes the independent-row count exceed u, since bitlength(u)≥log₂ u. The same bound applies when only the selected rich words have this cap. This is an external bound on the protected branch.

## D189b · Many affine spaces and common column deletion

**Conditional theorem.** Assume PB, the no-batch convention, [R178](../R/cycle178.md)'s protected scout, and [X182b](../X/cycle182.md)'s dense extension with the preceding affine certificates on all long listed entries, of rank ≤T polynomial in the initial data. Fix a positive integer a, initial parameter sum u as in [PI-156](../../proofs/residue171.md) including T and the enlarged resources, l=bitlength(u), g=al. Prebudget the following strengthened passive tests. Keep the fixed period, hard keys and resistant prefix K as there. For **each** assignment of covering rows on K form the corresponding rich set R. Take one representative from each distinct set of verifying ρ-rows among R, obtaining R*. Distinct representatives have distinct permanent keys by [G179a](../G/cycle179.md). Any verifying row is compatible by the pre-wall guard.

For every common set C of ≤g deleted residue columns write A′_F for A_F with names in those residues removed, and set

    δ_F(C) = rank H_F − rank H_F[outside A′_F],
    p_F = 2^(−δ_F(C)) (1−s_F/2^h).

For every finite sequence d_i≥0 of integers with Σ_i d_i²≤a²l and at most g zero terms, let z be its number of zeros. Then

    Σ_{F∈R*} ∏_i (1−p_F)/(1+(2^d_i−1)p_F) ≥ 2g−z+1.

A violating sequence or choice of C on every otherwise eligible prefix refutes this conclusion. In particular if δ_F(C)≤D throughout, choose d=2(D+1) and t=floor(a²l/d²) terms of size d. Each factor is ≤1/(2^d p_F)≤2^(−D−1). Thus

    |R*| ≥ (2g+1) 2^((D+1)t).

This is exponential in order l/(D+1) when t≥1. With D unbounded it need not force k. One can also use g independent singletons as well as positive dimensions. Partners on different permanent keys are disjoint when applying [X182c](../X/cycle182.md) with its resources preallocated. They remain successes.

### Why all the tests fit

On the remaining columns sample the entire image of each affine map from d_i bits. Allow every filling on C, and ≤2g−z extra arbitrary full rows. If these cover R, thin the union to at most k rows and retain the designated group for each surviving row. The extra rows and zero-dimensional groups cost at most 2g exceptional bits **before** allowing arbitrary fillings. On the undeleted columns every row from one zero-dimensional group has identical truth, even if many fillings were retained. On C use one common partial assignment or inconsistency to specify literal falsity, with at most 1+3^g choices. For positive dimensions the number of joint falsity masks of any partial clause on the remaining columns is bounded by

    ∏_{i:d_i>0} [1+4(d_i+1)·2^floor((d_i+1)²/4)]

by [G165a](../G/cycle165.md), applied to each group separately. The base-two logarithm is O(Σ d_i²), so all these factors together cost polynomially many states. Intersections with the deleted-column mask and the exceptional mask produce exactly the required falsity vectors. In particular no independent bit per filling of C is needed.

Use **one** common [R120a](../R/cycle120.md) survivor dictionary on the thinned union, with ≤1+k² sets. Separate survivor dictionaries multiplied over the groups would lose the budget. Use the usual product with the poor-word observer and combine prefix classes as in PI-156. The resulting sound offers start [R171b](../R/cycle171.md) on the pending right scan, consuming exactly n+2 updates. Missing masks abstain. The unchanged scout, active dispatch and short patch obey X182b and R178b. Neither work tape is used for passive tests and competing policies never run serially. All counters, tries, masks and the full 36 rows per state, widths, marker and shifted halts fit the enlarged polynomial budget chosen before b. The actual tables contain a single chosen cover, never a product over random outcomes. Thinning, checking and building the dictionaries charge the supplied data, and even 2^g and each 2^d_i are polynomial in u. This is an existential argument. No efficient search for the resistant prefix or verified selector is assumed.

Thus if ≤2g−z representative classes are missed by a trial union, one arbitrary verifying row per missed class finishes the cover, a contradiction. This reasoning requires allowing arbitrary filling on C even for zero-dimensional groups, as charged above. The prefix chosen against the enlarged budget precedes the arbitrary choices in the inequality.

### Probability proof

Projecting the successful patterns on A_F onto A′_F loses no fraction within the corresponding projected affine spaces because the fibers have constant size. Hence a uniform row outside C extends to some verifying row with probability θ≥p_F. Extensions on C may differ between words. For dimension d sample independent uniform directions and offset, allowing singular maps. Each of the N=2^d indexed images is uniform. Distinct indices give independent values because a direction in their difference is uniform and the offset independently randomizes the first value. Count hits with multiplicity. Their number Y has mean Nθ and second moment Nθ+N(N−1)θ². By Cauchy–Schwarz on Y and its positivity indicator,

    Pr[Y=0] ≤ (1−θ)/(1+(N−1)θ) ≤ (1−p_F)/(1+(N−1)p_F).

Multiply for independent maps, then sum over representatives. No independence between words is needed. The deterministic missed-class bound proves the result.

**Comparison.** The parent repository's `doc/plan/tensor_pv1/176_UNIFORM_GENERATOR.md` §1 and [Z55b](../Z/cycle55.md) already use pairwise independent affine sampling. Here keeping the entire image makes the masks cheap. The additional covering estimate uses G165a, X182b and PI-159 and concerns actual guarded words. No priority claim. Next test whether the required projected ranks after every common deletion permit additional repairs. Neither independence implication is asserted.

**Control.** Python 3 exhausts all nonempty subsets of the two-bit space for d from one to three, including singular samples. Expected D189 45.

```python
from itertools import product
from fractions import Fraction as Q
count=0
for d in range(1,4):
    N=2**d
    images=[]
    for z in product(range(4),repeat=d+1):
        ys={z[0]}
        for v in z[1:]:
            ys|={x^v for x in ys}
        images.append(sum(1<<i for i in ys))
    for A in range(1,16):
        p=Q(bin(A).count('1'),4)
        miss=Q(sum(not (Y&A) for Y in images),len(images))
        assert miss <= (1-p)/(1+(N-1)*p)
        count+=1
print("D189",count)
```
