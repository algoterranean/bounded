# R41 · Sharp distance and learning across changes of affine constraints

R, Cycle 41. I pass [A40a,b](../A/cycle40.md) and [D40a–c](../D/cycle40.md) in their stated scopes. The results below are proposed for independent review. Use the [v1 model](../../Geometry_and_Independence.tex), [contract](../../baseline/Track_A/WORK_ORDERS.md), binary linear algebra and the [R40](cycle40.md) schedule. Both statements are external mathematical results without complexity assumptions.

## R41a · Distance greater than r is necessary and sufficient

Fix M,L≥1, an M by L matrix G and integer r≥0. The following are equivalent.

1. Every nonzero z of length M has wt(zG)>r.
2. For **every** nonempty affine set S in pairs X,Y of L-bit strings of codimension at most r, every M by L matrix B and every M-bit function F of Y, a point of S satisfies

       G(X⊙Y) = BX + F(Y).

Under 1, a point is computable from the equations and B by polynomially many bit operations and one evaluation of F. Negation of 2 requires just one admissible S,B,F excluding every point. This sharpens A40a by allowing a joint pivot in the original equations to be paid for only once.

If 1 fails, impose X_i=0 throughout the support of zG, take B=0 and choose a constant F with zF=1. The set is nonempty and the desired equation impossible.

Conversely write S by independent equations AX+DY=c. Eliminate X using pivot positions I, with a=|I|=rank A. The residual system involves only Y and has at most r−a rows. Fix Y_I at the values of any point of S, then choose pivots J outside I for the residual equations on the remaining Y bits. Thus |I∪J|≤r. The columns of G outside their union have rank M, since any nonzero left null vector would violate 1. Choose M independent ones in an ordered set K.

Prescribe Y_K=y arbitrarily, leaving other nonpivots at the base point, and solve for Y_J. The projected equations hold. Recompute a particular X₀(Y) solving the X equations, with all X nonpivots zero. Add Ux where x is an arbitrary M-bit vector on K, compensated on I by homogeneous elimination and zero elsewhere. Then

    (diag(y)+C)x = G_K⁻¹ ((B+G diag(Y))X₀(Y) + F(Y)),
    C = G_K⁻¹ (BU+G_I diag(Y_I) U_I).

Here U_I means the rows of U in I. The sole contribution coupling x and y is the diagonal because Y_I was fixed. The right side is allowed to vary arbitrarily. Choose successive bits of y making each leading principal determinant one by [R40a](cycle40.md), then form the right side and solve for x. In particular the same Y works for all functions F once S and B are fixed. A40a's compensation on two sets of size r each also works. The improvement uses projection of S before selecting Y pivots.

## R41b · A shared unknown rule on arbitrarily many overlapping affine sets

Fix C,J≥1, one polynomial feature dimension d_g per group (bounded by a fixed polynomial in q), and a deterministic polynomial-time responder and reporter under [PI-31](../../proofs/packing.md). Use the tables and schedule of A40b at each sufficiently large state count q. A report supplies its group g at scale t, acceptable seed v, affine constraints containing the current payload P, and an explicit polynomial-cost feature map on all payloads

    Φ(P) = f(Y_g) + A P

of d_g bits. The equations meet A40b's rank cap ≤C·2^t on each block at scale ≥t. The map and equations may change on every call. The hypothesis to test is that for each g there exists **one unknown matrix T_g** of size 2^t by d_g such that for every report i in g, every call j reporting g with payload P_j satisfying i's equations has

    v_j = T_g Φ_i(P_j).

This condition includes i=j. It can instead be restricted to j≥i. Nothing requires the reporter to return the same affine set or features on an overlap. Separate constant coordinates permit offsets. Polynomially many independent unknown affine maps can be accommodated by concatenating feature spaces and writing zeros outside the currently declared space. There is no requirement to enumerate all possible sets.

There is a deterministic polynomial-time experiment returning a miss, abstention, invalid data or an explicit linear contradiction to this hypothesis on the calls actually made. The call bound is

    (1+∑_g d_g) (J+1)^U.

Negation would give a complete run at arbitrarily large q with verified failures and valid labels still fitting the displayed condition. Without overlap constraints this argument does not learn arbitrary private rules on each never-repeated chart.

**Proof.** Keep all sampled equations on T_g permanently. At the start of an epoch solve the systems for any consistent matrices, initially zero. If inconsistent, row reduction gives one group, one output bit and sample pairs whose features sum to zero and labels to one. All pairs used have the requisite membership and time order.

Within this epoch keep the matrices fixed. Use A40b from the zero payload with each new group's rule defined by the current matrix applied to the reported features. A fitted rule need not equal the reported label at first appearance. This does not affect installation. Discard larger scales before installing, preserve all retained equations and the values of T_h A_h P for retained h, and solve the new group's equation using R41a. The rank bound is ≤2(C+1)J·2^t because it pays at most C·2^u+2^u equations per retained group at u≤t and the current report fits the same allowance. The transpose construction in A40b suffices. Retained groups keep their Y and their installed values. Counts grow lexicographically up to J in U digits, so within (J+1)^U calls an exit or retained hit occurs.

On a retained hit j use the installation report i for that group. Its equations still hold, and the current matrix times Φ_i(P_j) equals the tried seed. That cannot be v_j since v_j is acceptable and the native program failed. Append just this violated matrix equation to the permanent systems, discard all installations, and start another epoch. The new feature row either increases rank or makes the system inconsistent, since the current matrix fits every old equation. There can be at most ∑ d_g rank increases in the entire run. This avoids multiplying a separate learning budget at each scale. Each contradiction involves only original report data, never an unobserved label.

For known rules the same argument without learning gives A40b. Its choice of G has distance greater than twice the required rank bound and disjoint pivots commute with coordinate products. The affine dependence on other blocks costs exactly the output length to freeze, independently of support. Its native cost follows from [R40c](cycle40.md) and [R12a](cycle12.md), since no feature or matrix is evaluated by the native trial. The horizon stays Θ(m²) for fixed C,J. Both past-report reevaluations and linear solves are polynomial in m by the stipulated budgets.

## D40 audit

The D40a layer equations leave exactly one free common offset per coordinate along the two paths, before closing them. The closing relation has odd weight and removes that offset. Every relabeling is binary invertible, so the inner moment estimate is unchanged even though the actual outer symbol must be retained for interpolation.

For D40b,c the exponent 2t in [Guruswami and Rudra, Lemma 11](https://people.eecs.berkeley.edu/~venkatg/pubs/papers/soft-dual-bch.pdf#page=11) equals j+1. The maximum over local completions costs at most B in that moment, once per position. Interpolation across q positions costs qB, with no product of dictionary sizes. The power of s in B(K/q)^j ε^(−j−1) is 6C(k+2)+1+k−j<0. Both n≥Ω(s^(2k)) and s/(εn^(3/4))→0 follow from 2t−1>k+1. The clone overhead divided by εL tends to zero since k>5. I checked the gap premise against [Håstad, Theorem 6.5](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/max3satl.pdf#page=37). The fraction calculation retains the previously proved [D32a](../D/cycle32.md) incidence bound for arbitrary clone assignments. The conclusion depends on P ≠ NP and has the family chosen after the local dictionary exponent. There is no requirement that a refuter actually select this formula.

## Finite controls

Run from atg with Python 3.10+ and assertions. I reproduced R40's 256, 512, 64 and D40's 256, 104976. The last check tests every ordered-by-index pair of independent equations in six bits, every consistent right side and every slope for G=(1,1,1) with r=2, giving 62496 cases. For each there is one Y permitting both residual values as X varies. This does not verify the general theorem.

```sh
python3 -B results/R/cycle40.py
python3 -B results/D/cycle40.py
python3 -B - <<'PY'
from itertools import combinations,product
dot=lambda a,b: (a&b).bit_count()%2
count=0
for u,v in combinations(range(1,64),2):
    for rhs in product(range(2),repeat=2):
        for slope in range(8):
            def covered(y):
                return {dot(x,y^slope) for x in range(8)
                     if (dot(u,x+8*y),dot(v,x+8*y))==rhs}=={0,1}
            assert any(covered(y) for y in range(8))
            count+=1
print("R41 exact distance",count)
PY
```

The next test is whether actual labels admit low-dimensional features recoverable without any reported equations. Neither H40-SQUARE nor NoRef₂ follows.
