# R51 · Learning cyclic mixed slopes from the actual selected words

Role R, Cycle 51. Proposed external result for PI and A review. Follow [v1](../../Geometry_and_Independence.tex), [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [R40a,c](cycle40.md) and the [R44 actual label convention](cycle44.md). All algebra is binary. There is no hardness premise.

## R51a · A deterministic obstruction on sampled squares

For every fixed positive integer C there is a family of legal q-state tables and a deterministic polynomial experiment. Against every fixed deterministic FP responder, at all sufficiently large q it produces at least one of the following on its actual calls.

1. A miss (including an invalid failure claim) or an overflow in the exact sense of R44.
2. Four calls at a common Y giving a nonzero square in the X variables of the named assignment word V.
3. At some scale t, a nonzero vector z of length M_t and **one distinct witnessed mixed edge into every column j of supp(zG_t)**. Each edge i→j has i at scale ≤t. Thus there are more than CM_t distinct destinations. The edges use actual calls, and each has a nonzero mixed difference already in the first M_t bits of V.

The negation would give complete runs at arbitrarily large q with actual valid nonoverflow replies and neither certificate on those calls. In particular a responder whose labels are affine in X and whose mixed dependencies into each scale have at most CM_t destinations from scales through t must miss or overflow. This includes arbitrary Boolean dependence of the slopes on Y with cycles. The stronger outdegree accounting below does not charge all sources.

**Layout.** Put w=floor(log₂ q), U=w+floor(log₂ w)−b with fixed large b, M_t=2^t, 1≤t≤U. Use one private block X_t,Y_t of L_t bits each per scale. Take the R40c transposed code G_t of M_t rows, L_t=O_C(M_t) and distance >CM_t. Trial H_t=G_t(X_t⊙Y_t). Set L=∑ L_t, N=∑ M_t and G the N by L block diagonal matrix. Let V(X,Y) be the first M_U named bits of the actual supplied assignment with zero padding. The names are sorted and gaps suppressed separately at each call. The map P duplicates the first M_t entries of V for each t into one stacked N-bit word. It is known and linear. A single call satisfying

    G(X⊙Y)=P V(X,Y)

would contradict an actual verified nonoverflow failure since the selected scale receives an acceptable assignment. We never assume agreement at an unselected scale is sufficient. The selected formula and even its scale may change on every call.

**Learned graph.** For every X column i put B_i(Y)=V(e_i,Y)+V(0,Y). Learn an edge i→j at level s only after finding a Y such that the first M_s bits of B_i(Y)+B_i(Y+e_j) are nonzero. Save the four actual calls. The edge then applies also at every larger level. Initially no edges are known.

**Choosing the columns.** Greedily choose M_t independent columns per block in increasing t. In block t exclude j having a known self edge at level t, or an incoming edge from a previously chosen i at level t. If the available columns no longer extend the local basis, take a nonzero z annihilating their span together with the already chosen local columns. Every column of supp(zG_t) must have been excluded. This proves 3 with the extra property that every nonself source belongs to the chosen prefix of length <2M_t. Otherwise the chosen ordered columns K=(k₁,…,k_N) give an invertible G_K.

**Testing a toggle.** Start at Y=0. At step r, j=k_r in block t, consider both Y and Y+e_j. For each of the chosen columns i through position r evaluate B_i at both points. If any difference is nonzero in the first M_t bits, store that mixed edge at level t and restart column choice. It was unknown at level t by construction. Otherwise the leading r by r submatrix of

    diag(Y_K) + G_K⁻¹ P B_K(Y)

changes only at its last diagonal element, since those rows of G_K⁻¹ use only blocks through t. Choose the point making its determinant one. The determinant difference equals the preceding leading determinant, equal to one by induction, starting with the empty determinant. Later toggles either cause a restart or preserve all earlier leading submatrices. At completion the full matrix is invertible.

**The final X.** With this Y solve the displayed matrix against G_K⁻¹ P V(0,Y), placing the solution at X_K and zero elsewhere. Query X. If there has been no miss or overflow then

    V(X,Y) ≠ V(0,Y)+∑_{i in supp X} B_i(Y),

since equality would give the forbidden stacked agreement. Along the path adding the support of X one bit at a time some edge i at a prefix u has difference unequal to B_i(Y). The four X values 0,e_i,u,u+e_i give certificate 2. If desired a coordinate square follows by moving from 0 to u one bit at a time and locating a change in this i-derivative.

**Cost.** The graph has at most UL² distinct level-edge entries. Each restart gains one. A pass needs O(N²) calls for the toggles and O(N) on the last path, giving O_C(m⁴ log m) calls for raw length m=Θ(qw). Linear algebra and graph storage are polynomial, including solving every determinant from scratch, and verification and parsing cost polynomial for the given FP exponent. The native machine has no view of the graph. Its one trial per scale uses the R40c code generator on products with the [R44c](cycle44.md) layout. Storage O_C(2^U+w²) fits by increasing b, the short trie handles n≤floor(w/4) and the emitter uses O_C(n polylog(n+2)) steps including copying and rewinds. The [R12a](cycle12.md) compilation, named output expansion, resets and verification stay inside (n+2)² for sufficiently large q. Overflow requires n>2^(2U)=Θ_C(m²).

## R51b · Bounded outgoing degree suffices even on cycles

Suppose V is affine in X on the calls for each fixed Y, and for each t there are at most A M_t self-sensitive positions in block t. Suppose each column i at a scale ≤t has at most D distinct nonself outgoing neighbors in that block. Sensitivity need only count the mixed differences witnessed by the experiment in the first M_t bits. Choose C≥A+2D. The chosen-prefix property bounds the excluded destinations by A M_t+2D M_t. Hence certificate 3 cannot arise. Affinity precludes certificate 2. This forces an actual miss or overflow. The code length constant may depend on A,D without affecting the argument. For example, any permutation of the Y coordinates, even a cyclic shift, may feed the X-column slopes individually with arbitrary vector outputs and arbitrary additive dependence on Y. A derangement has A=0, D=1.

**Why self independence alone is insufficient for this agreement argument.** For U≥2 take G_U to be the direct sum of two equal-size row codes of distance >CM_U, with the second summand split again into two positive row blocks each of that distance. Such a constant partition is possible by the same code with increased constants for U≥2. For the last two blocks let p be parity of all their Y bits. On the first of those two blocks put the corresponding rows of V equal to

    e₁ + G_block (X_block ⊙ (Y_block + p·1)).

On the second use the same expression with p replaced by 1+p. Set all other named bits to zero. Every slope column is independent of its own Y_i, because adding p cancels that bit. Nevertheless comparison to H_U is impossible on the first of the two blocks when p=0 and on the second when p=1. The obstruction concerns candidate labels, with no claim these labels can arise from verified failures. It disproves a blanket simultaneous-agreement lemma even for affine slopes in Y without self dependence.

**Limits and next test.** The experiment uses projections on all calls including those selecting a different scale. One fixed scalar difference can cover many columns. No unconditional bound on mixed destinations for a real selector follows, nor does this remove overflow or resolve NoRef₂. The next falsifiable question is whether a trial combining two distinct label geometries can force a common derivative obstruction despite the selector changing formulas.

**Reproduce** from atg with Python 3.10+ and assertions. The following finite control checks two duplicated basis rows, slopes on a cycle and every assignment of constant slope columns. Expected and observed output is R51 cyclic 1024. This is a determinant diagnostic only.

```python
from itertools import product
count=0
for a,b,c,d in product(range(4),repeat=4):
    # G has two copies of each basis column. Neighbors form a cycle.
    columns=[1,1,2,2]
    for i in range(4):
        j=next(k for k in range(4)
               if columns[k]!=columns[i] and k!=(i+1)%4)
        def residual(k,y):
            return ((a,b,c,d)[k] ^ (3*((y>>((k+1)%4))&1))
                    ^ (columns[k]*((y>>k)&1)))
        y=next(y for y in (0,1<<i) if residual(i,y)&columns[i])
        assert any(len({0,residual(i,z),residual(j,z)})==3
                   for z in (y,y^(1<<j)))
        count+=1
print("R51 cyclic",count)
```

