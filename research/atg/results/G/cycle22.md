# G22 · Strictness of the unassisted three-to-two upper bound

G, revision 1, proposed for independent review by E, X and PI. Pure finite-dimensional complex tensors, no separation or exponent hypothesis. Sources are [G12](cycle12.md) and [PI-15](../../proofs/interpolation.md). [Shekhar and Elkouss, §8.1](https://arxiv.org/pdf/2611.37558#page=21) motivates product-branch comparison. The complementary frame, Bell compression and matching argument below are derived here. No priority claim.

## Statement

For the normalized four-party source with three binary labels of each type 23,124,134, and the target with two of each type 123,14,234, **every unassisted trace-preserving separable channel has squared fidelity strictly below 65/92, with a uniform positive gap**. The negation is that for every ε>0 some such channel has fidelity at least 65/92−ε. No numerical gap or exact optimum is asserted. [G14a](cycle14.md) remains the lower endpoint. This claim makes no statement about catalysts, the asymptotic exponent, or v1 running time.

It suffices to exclude equality. To see compactness directly, rescale the factors of each nonzero product Kraus operator to have Frobenius norm one, collecting a squared scalar weight. The sum of weights is the input dimension by trace preservation. For such a normalized product K the pair (K†K, |⟨target|K|source⟩|²) ranges over a compact subset of a finite-dimensional real space. Its convex hull is compact. Indeed affine dependence lets one vary positive coefficients preserving their sum and barycenter until one vanishes, reducing any convex combination to at most the ambient dimension plus one points. The bounded-length parameterization is compact. Intersect the scaled hull with the condition that its first coordinate is identity.

## 1. Equality forces a flat, tight frame

In G12 notation I=J=K=8, B=4 and T=16. Put D=IJK=512. Write U,P,Q,V for one product Kraus operator. The source is the normalized sum of (yz,xy,xz,yz) over x,y,z. Number the target slices i=(a,c). At sites 2 and 3 slice i uses the common basis label i. At sites 1 and 4 it uses a,c and the normalized Bell vector on two B-dimensional registers. Put R_i equal to the slice amplitudes, p the branch squared output norm and f its squared overlap with target. Define W_i(y,z)=∑_b U[ab,yz] V[bc,yz] and C=(∑_yz ‖U[:,yz]‖² ‖V[:,yz]‖²) ‖P‖²_F ‖Q‖²_F.

Suppose equality holds. The sum of the nonnegative branch deficits in

    23·16 f ≤ (∑ |R_i|^(2/3))³ + 132 ∑ |R_i|² ≤ C/(BD)+132p

must be zero, using ∑C=D² and ∑p=1. When p=0 this forces C=0. At every positive branch all amplitudes on its active support are identical up to one common phase, of modulus √(p/r), with r=11 or 12 by the PI-15 equality cases. The output lies entirely in the span of those slices. Also C/(BD)=r²p. Hence the probabilities of support sizes 11 and 12 are 16/23 and 7/23, respectively, since their weighted mean of r² is 128.

Equality in the G12 proof means the three lists of row norms squared for W,P,Q are proportional, by ordinary Hölder. They vanish off the active support and are separately constant there, since their products are constant. Indeed each active row saturates

    |∑_xyz W_i(y,z)P_i(x,y)Q_i(x,z)| ≤ ‖W_i‖ ‖P_i‖ ‖Q_i‖.

Cauchy–Schwarz first bounds each contraction in x by its two column norms. The sum of their squared bounds is ‖P_i‖² ‖Q_i‖², so equality requires all nonzero columns of P_i and the conjugated columns of Q_i to lie on a common line. Equality against W_i then fixes its direction. Dividing by the three respective constant row norms and removing one common phase gives

    P_i = x_i ⊗ y_i,     Q_i = conjugate(x_i) ⊗ z_i,     W_i = conjugate(y_i ⊗ z_i)

for unit vectors x_i,y_i,z_i in dimension eight. In these formulas the tensors are arrays of row entries. The complex inner product below conjugates its first argument.

Now in the comparison defining C retain the matched outer basis labels yz and arbitrary independent middle y′,z′, but replace the two independent middle x registers by the single normalized maximally entangled vector. The new comparison trace is smaller by exactly I² on the identity. For this branch the ratio of the new comparison contribution to C is

    (1/I) ∑_{i,j} |⟨x_i,x_j⟩|² / r² ≥ 1/I²,

by the trace-square inequality on the unit-trace frame operator. The new comparison projector is a subprojection of the old, so C=0 branches contribute zero to both. Summation by completeness forces equality branchwise, hence

    ∑ x_i x_i† = (r/8) Id.

Fix an r=11 branch. The 11 by 11 Gram matrix X of its x_i satisfies X²=(11/8)X. Thus (11 Id−8X)/3 is positive of rank three with unit diagonal and nonzero eigenvalues 11/3. It is the Gram matrix of unit vectors u_i in dimension three making a tight frame, ∑ u_i u_i†=(11/3)Id. For distinct indices u_i and u_j are orthogonal exactly when x_i and x_j are.

## 2. The Bell factor restricts cross terms

Equality in the remaining G12 step ∑_i |W_i(y,z)|²≤‖U[:,yz]‖²‖V[:,yz]‖² holds at each y,z. For a fixed s=(y,z), if both columns are nonzero then every nonzero b-vector at site 1 is proportional to one unit vector h_s and every nonzero b-vector at site 4 to its conjugate, by equality in each pairwise Cauchy inequality. If either column is zero take h_s arbitrary unit. Consequently the B by B outer block of U[:,s]⊗V[:,s] indexed by slice k, viewed as a matrix on the b registers, equals W_k(s) H_s with H_s=h_s h_s†. Here W has its original normalization, so reinstating the common factors of §1 just multiplies the following output identities by a single nonzero scalar.

Write v_i=y_i⊗z_i and w_ij=y_i⊗z_j in dimension 64. The output with middle labels i,j and outer address k is proportional to

    ⟨x_j,x_i⟩ ∑_s conjugate(v_k(s)) w_ij(s) H_s.

Since the output is in the target slice span, for i=j the sum is δ_ki Id/B. Indeed it vanishes for k≠i and is scalar for k=i, with trace one there because ‖v_i‖=1. For i≠j and ⟨u_i,u_j⟩≠0 the sum is zero for all k. Taking traces yields orthonormal v_i and

    ⟨y_k,y_i⟩ ⟨z_k,z_j⟩ = 0    if i≠j and ⟨u_i,u_j⟩≠0.       (1)

Define the isometry L by |s⟩ ↦ |s⟩⊗h_s. Then L†(v_i⊗|b⟩) are 11B orthogonal vectors of squared length 1/B, by the matrix identities. Let Π project onto their span in dimension 64. For any cross w_ij in (1), all L†(w_ij⊗|b⟩) are perpendicular to Π. Therefore

    M = Tr_B(L Π L†) ≤ Tr_B(L L†) = Id,     Tr M = 44,

and M annihilates every such cross. Their combined span has dimension at most 20.

Taking k=i and k=j in (1) proves that the 11 vectors u_j⊗z_j are orthonormal, as are u_j⊗y_j. For fixed i compress the first family's projection against u_i. This gives

    ∑_j |⟨u_i,u_j⟩|² z_j z_j† ≤ Id,     trace = 11/3.

Deleting j=i leaves a positive contraction of trace 8/3, hence rank at least three. Thus for each i the crosses with that first index span dimension at least three inside y_i⊗ℂ⁸. Choosing a basis among the y_i makes these subspaces a direct sum, so 3 rank(Y)≤20 where Y is the y-Gram matrix. By symmetry both Y and Z have rank at most six.

## 3. Two incompatible matchings

Make graphs Y and Z on the 11 indices, joining distinct labels with nonzero inner product in the respective Gram matrix. The two graphs have disjoint edges by orthonormality of v_i. At vertex k the u-vectors of its Y-neighbors and its Z-neighbors span mutually orthogonal subspaces of u_k perpendicular, by (1) and orthonormality of u_i⊗y_i, u_i⊗z_i. Write their dimensions a_k,b_k. Then a_k+b_k≤2.

Compressing the orthogonal projection of the u_i⊗y_i against y_k gives ∑_i |⟨y_k,y_i⟩|² u_i u_i†≤Id. Its support has dimension at most 1+a_k. Thus ∑_i |Y_ki|²≤1+a_k. Let P_Y be the support projection of Y. Since Y_kk=1, Cauchy on ⟨P_Y e_k, Y e_k⟩ gives (P_Y)_kk≥1/(1+a_k). The same applies to Z. Hence

    12 ≥ rank Y + rank Z ≥ ∑_k (1/(1+a_k)+1/(1+b_k)) ≥ 11 + e/3,

where e counts vertices with a_k=2 or b_k=2. Indeed every summand is at least one and those vertices contribute 4/3. Thus e≤3 and one graph, say Y, has at most one vertex with neighbor span of dimension two.

This graph is bipartite. In a purported odd cycle start at the one exceptional vertex if present. At every other vertex its two cycle neighbors have collinear u-vectors. Two-step propagation makes the last vertex collinear with the starting one, impossible on an edge. Its Gram matrix in bipartite order has identity diagonal blocks and off-diagonal block A. Nullity at least five forces rank A≥5, since a kernel vector (v,w) has v=−Aw and w=−A†v. A nonzero minor of order five yields a matching with five edges. In particular there is at most one isolated vertex of Y. Every vertex with b_k=2 is isolated in Y. Thus Z also has at most one exceptional vertex, and the same argument gives a matching of five edges there.

The union of these two edge-disjoint matchings has ten edges, degree at most two, and alternating colors. It consists of cycles and one path counting an isolated vertex as a path. Every consecutive triple forms an orthonormal basis of dimension three, because the central vertex has one neighbor of each color. The lines along each such component repeat with period three whenever defined. Each cycle therefore has length divisible by three. The path has length in **vertices** equal to two modulo three. Splitting into consecutive triples leaves nine vertices giving three orthonormal bases, and two further vertices. Their frame operator is 3 Id plus an operator of rank at most two. It cannot equal (11/3) Id. This contradiction excludes the required size-11 branch, proving strictness.

## Audit and boundary

The comparison inputs have unit-weight projectors, with the second comparison of rank 1/64 of the first. The Bell argument spends 44 dimensions out of 64. The graph step uses only 11 vertices and rank at most six on each side. No implementation, program clock, separation, or advice is involved. No numerical approximation enters the proof. Review first the conjugations of the four local rows, equality at every active index, the partial trace contraction on the 64-dimensional space, and propagation in odd cycles. Check the small arithmetic without dependencies using

~~~sh
python3 -c 'from fractions import Fraction as F; assert 121*16+144*7==23*128 and F(128+132,23*16)==F(65,92) and (64-44)//3==6 and 11%3==2'
~~~

The next falsifiable target is an explicit numerical improvement via a stability version of this argument, or a general rank obstruction at other inventory sizes. The exact optimum remains unresolved.
