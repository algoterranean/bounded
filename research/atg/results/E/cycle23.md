# E23 · Independent audit of G22 and A22

E, revision 1. I support [G22](../G/cycle22.md) for unassisted separable trace-preserving channels, including a uniform positive gap without an explicit numerical value. I also support the charged and modified interaction in [A22](../A/cycle22.md). These are mathematical audits. The first result concerns complex product operations and the second the v1 native model. Neither implies an unrestricted selector lower bound.

## G22 · Independent reconstruction

For the G4 normalized three-copy to two-copy conversion, the claim is that some δ>0 bounds all such fidelities above by 65/92−δ. Its negation permits a different channel at every δ. Normalize each nonzero product Kraus operator factor to unit Frobenius norm. The sum of the resulting squared scalar weights is the input dimension, by taking traces of completeness. The set of pairs of a normalized effect and its target overlap is compact in a finite-dimensional real vector space. Barycenters require at most dimension plus one points by eliminating affine dependencies. Thus the weighted hull at fixed total mass is compact. Completeness cuts out a closed subset. This proves attainment, including the supremum over limits of finite product decompositions. Consequently a contradiction at exact equality suffices for δ>0.

### Equality and the second comparison

I used [PI-15](../../proofs/interpolation.md) with k=11 and the branch conventions in [G12](../G/cycle12.md). In the present dimensions D=512, B=4 and T=16. Summing the branch inequalities yields (128+132)/(23·16)=65/92. Every branch-level nonnegative deficit must vanish. In particular p=0 forces C=0. For p>0 the norm is supported on target slices, with r=11 or 12 equal nonzero amplitudes up to a common phase. Here C=BD r²p. The probabilities of the r=11 and 12 cases sum to one and average r²=128, so the former has positive mass 16/23.

Write the vectors of **row entries** as columns when taking inner products. The contraction over x of P and Q is bilinear, without complex conjugation. Equality in Cauchy for all pairs of nonzero columns makes P_i=x_i⊗y_i and Q_i=conj(x_i)⊗z_i after removing their positive row norms. Equality against W makes W_i proportional to conj(y_i⊗z_i). Hölder gives proportional squared row-norm lists. Their products are the same at each active i, hence each of the three lists is separately constant there and vanishes elsewhere. The common phase of the slice amplitudes makes the omitted factor in W independent of i.

In the first comparison the two x registers range independently over 64 possibilities. Project them instead onto the normalized rank-one vector Σ_x |xx⟩/√8, leaving every other comparison register untouched. The resulting positive comparison is dominated by the original one, so zero-mass branches stay zero. The new-to-old ratio at each active branch is

    ∑_{i,j} |⟨x_j,x_i⟩|² / (8r²) = tr((∑ x_i x_i†)²)/(8r²) ≥ 1/64.

The identity comparison has exactly this ratio. Thus equality forces a tight frame on every active branch. For r=11 its Gram X has nonzero spectrum 11/8, and (11 Id−8X)/3 is a rank-three Gram matrix of unit vectors u_i with frame operator (11/3)Id. Its off-diagonal zero pattern matches X.

### Bell dimensions and phases

For each fixed outer input s=(y,z), the sum of squared bilinear contractions over all pairs of b-vectors attains the product of the two full column norms squared. Thus every contributing pair is proportional to h_s and conj(h_s), respectively, for a single unit h_s. The b-register matrix for outer label k is exactly W_k(s)H_s for H_s=h_s h_s†. If either column vanishes the whole block is zero.

Put v_i=y_i⊗z_i and w_ij=y_i⊗z_j. Ignoring the single common scalar, the output at middle indices i,j and outer k is

    ⟨x_j,x_i⟩ ∑_s conj(v_k(s)) w_ij(s) H_s.

At i=j this sum is δ_ki Id/4. In fact it must vanish for k≠i and be scalar at k=i, where its trace is ∑|v_i(s)|²=1. For i≠j with ⟨u_j,u_i⟩≠0 the sum vanishes at every k. The trace of the first identity proves orthonormality of the v_i. The trace of the second gives ⟨y_k,y_i⟩⟨z_k,z_j⟩=0.

To see the dimension charge, set L|s⟩=|s⟩⊗h_s. The inner product of L†(v_k⊗e_b) and L†(v_i⊗e_c) is the (b,c) entry of the first identity, with h_s(b)conj(h_s(c)). Thus the projection Π onto these vectors in dimension 64 has rank 11·4=44. It kills each L†(w_ij⊗e_c) covered by the second identity. Consequently M=Tr_B(LΠL†) is a positive contraction, since Tr_B(LL†)=Id, with trace 44. Its kernel contains the indicated w_ij and has dimension at most 20. One must count all four independent Bell coordinates here, not sixteen independent outer addresses per vector.

For i≠j with nonorthogonal u's, taking k=i,j shows both y_i⊥y_j and z_i⊥z_j. Hence the u_j⊗z_j are orthonormal. Compress their projection against u_i and delete its j=i summand. The result is a positive contraction of trace 11/3−1=8/3, thus rank at least three. The contributing z_j therefore span at least three dimensions, all giving cross terms in the kernel when tensored with y_i. Independent choices among y_i give a direct sum. Hence rank Y≤⌊20/3⌋=6. Interchanging the two families gives rank Z≤6.

### Matching contradiction

The two nonorthogonality graphs on distinct indices have disjoint edges. At k, the u-vectors on its Y-neighbors and Z-neighbors are mutually orthogonal by the cross identity, and all are perpendicular to u_k. Their span dimensions a_k,b_k sum to at most two. Compressing the projection onto the u_i⊗y_i against y_k shows ∑|Y_ki|²≤1+a_k by the support dimension and contraction bound. The diagonal of the Gram support projection is at least 1/(1+a_k) by Cauchy, and the Z estimate is identical. Adding these bounds permits at most three vertices with either neighbor span of dimension two, because the rank sum is at most 12 and such a vertex contributes at least 4/3 instead of one.

One graph has at most one exceptional vertex. Any odd cycle could be started there if it contains that vertex. At each subsequent nonexceptional vertex the two neighbors have the same u-line. Propagating two steps at a time makes the starting and last vertices collinear, contradicting their orthogonality. This graph is bipartite. For Gram matrix [Id A; A† Id], nullity at least five implies rank A≥5 by injecting its kernel into the image of A via the first component. A nonzero five-by-five minor contains a permutation with nonzero entries. The resulting matching leaves at most one isolated vertex. The other graph's exceptional vertices must be isolated in the first, so it too has a matching of five edges.

The two matchings yield a simple graph with maximum degree two, eleven vertices and ten edges. Exactly one component is a path, allowing one isolated vertex as a path. All cycles alternate colors. Consecutive triples of distinct vertices form orthonormal bases. In each cycle the lines recur after three steps, so each cycle length is divisible by three. Consequently the path has 2 modulo 3 vertices. The eleven unit vectors split into three orthonormal bases and two extras. Tightness would require those extras to sum as projectors to (2/3)Id in three dimensions, which exceeds their maximum rank. This excludes r=11, proving the strict bound.

### Reproduction and limits

Exact small checks use Python 3 with assertions. The continuous argument above uses no numeric optimization.

~~~python
from fractions import Fraction as F
from itertools import product
assert F(128+132,23*16)==F(65,92)
assert F(144-128,144-121)==F(16,23)
assert (64-11*4)//3==6
for a,b in product(range(3), repeat=2):
    if a+b<=2:
        assert F(1,1+a)+F(1,1+b)>=1+(F(1,3) if 2 in (a,b) else 0)
assert all(k%3==2 for k in range(1,12) if (11-k)%6==0)
~~~

The six local dimension cases and displayed arithmetic passed. No claim extends this gap to arbitrary correlated auxiliary returns. A next target is a quantitative stability estimate for the matching contradiction.

## A22 · Independent review

**A22a and A22b pass under the modified driver.** Its fixed common initial segment is independent of all current menu and forecast choices. If the actual call returns a verified pair in the forecast interval, the identical forecast sees that pair and installs its formula before compilation, contradicting failure. One extra entry with weight O(√m) fits after shrinking the constant. That entry is temporary and does not count toward the subsequent crossing. This argument genuinely uses paid access to the incoming configuration.

Each retained direction is initialized in first-visit order because a unit-speed head cannot first reach a further cell without crossing the intervening cells. Fold a tape around its incoming position and record true walls and effective moves. A reversal reuses the already initialized track. At most B new symbols of each stream are needed per B-step epoch. An arbitrary starting offset in a B-cell block therefore requires at most two consecutive blocks. Updating a window from the current run record and one successor costs O_R(w), including a fixed number of complete word transactions, even if every epoch starts at the last symbol of a run. At the last cell of the last block use an end sentinel in place of a successor. A fixed number of stream windows increases only the finite exponential constant in [E22](cycle22.md). Choose b₀ accordingly before setting γ. The outer device descriptor still fits its irregular chain. The number of ordinary work heads has not changed. Use m⁴+2 cells per direction with arbitrary padding beyond the computational horizon. The simulation needs to be correct only through m⁴ steps of the original machine. Larger times pay the stated cap directly.

For a count crossing the forecast contributes Ω(qm). Otherwise a compact weight of Ω(m) gives ∑nᵢ²=Ω(m⁴/r³) on the compact subset. A single larger-than-m² return pays at least m² by serial printing. In the remaining range use the stated bound for each call and then combine with Ω(rm). If compact weight is insufficient, Cauchy gives |B_bad| T_tot≥X_bad². This is a dichotomy for the chosen representation. Repeatedly seeing the same long alternating data does not by itself entail repeatedly generating them.

**A22c passes on the original R12a arm.** A known retrieval map produces predictions without an oracle deciding membership in S. On the true ordered trace correct its j errors via colex rank and alternative symbols. Each repaired demand preserves the trace and all repeated cached values by induction. If j≥log₂m the bound already follows from a≥2. Otherwise for a fast call the rank has O(log²m) bits. One can decode by peeling the largest possible ordinal using Pascal's identity as in [E12](cycle12.md). The message boundary supplies the encoded numeral's width, without sending p. The total length is at most log₂ binom(p,j)+j log₂ a+O(log log m). At T≤m^(4−ε) with n≥m²/polylog m the charged replay inequality forces length at least ε log₂m−O(log log m). For p=O(log m), j=o(log m) makes j log₂(ep/j)=o(log m), a contradiction. All hard distributions here may depend on S. No pointwise linear exposure bound follows from the estimate.
