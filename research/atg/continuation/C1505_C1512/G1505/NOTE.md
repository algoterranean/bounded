# G1505 — Three-site signed source rectangle bounds invisible to all cut Smith profiles

This extends ROOT1503.2's genuinely moving nonlinear first-failure spaces to three placed sites. It gives a concrete signed source family in which the simultaneous adelic contradiction uses a true multileg flat upper bound, and **even the exact all-cut Smith invariant profiles of an allowed simultaneous block pair** cannot rule out a decomposition of the anchor. It is a restricted, non-posthoc structural source result; simple odd matching parity independently proves its feasibility. No general ordinary E noncollapse or PV independence is established.

## 1. Actual source and independent first-stage indexing

Let q=9, n=q²=81. Use the ROOT1503.2 source of two independent genuine initial witness indices (i,j), with i an odd-path vertex and j a column in {0,...,n−1}. The row path has E=n²+1 edges of each color, alternating colors1/2, and r=2E+1=13125 vertices. Each first-stage raw formula can be a binary comparator CNF with uniquely forced Tseitin gates, selecting exactly the legal index range (or the explicit exclusion clauses), actual constant-YES code Hyes, literal degree2, genuine first terminal and original packed record, and distinct complete challenge pairs. As in E1470 and ROOT1503.2, later source terms choose actual legal Fno or Ftaut according to public flags and the two selected index bits/words; on Hyes, Fno admits no verifying separate witness while Ftaut does. Terms are FP in the explicit indices/flag tables and may depend on the shared actual earlier physical data. They do not choose flags based on the candidate's selected i,j.

Failure rectangles B_1=S_1×C_1 and B_2=S_2×C_2 use row sets S_i that are unions of selected edges of the corresponding color, and arbitrary column subsets C_i. As in ROOT1503.2, require disjointness by public flag validation, or set the second rectangle empty whenever a public overlap is selected. Then these are actual first-failure blocks, not unrelated failure sets. At each stage use distinct complete challenge tags and consistent actual replies; every passing candidate gives a coherent finite ground Skolem diagram satisfying original Q. No formula-only witness caching. Parent ROOT1503.2 already provides actual original checker controls of this source pattern, including range exclusion and both types of rejected branch. The enlarged finite index domain is the same external source construction; no claim of a new full native replay of every candidate here.

If all candidates fail, the two actual first-failure rectangles partition the full r×n grid. Independently there is an elementary contradiction: at any fixed column all covered rows would be a disjoint union of even-sized row sets (complete colored matching edges), but r is odd. We do not hide this simpler proof. The point of the construction below is a nonlinear *multileg* geometric information gain over linear block lattices and all flattening Smith/rank profiles, with weights determined before knowing which candidate survives.

## 2. Exact anchor geometry, different moving wire templates

Place three sites A,B,C at the vertices of an equilateral triangle of side 1. Their alphabets have size n=q². Let X₀ be the tensor product of three EPR/diagonal q-label wires on pairs AB, BC, AC (group two incident labels at each site). Explicitly on basis labels (i,k) at A, (i,j) at B, (j,k) at C it has coefficient1 for every i,j,k∈{0,...,q−1}, and zero otherwise. Use anchor X=16 X₀.

For any full homogeneous flat F, the two-site wire rule, multiplication, and coincident-leg grouping give **exactly**

    F(X)=3 log q=log729;   ||X||₁=16 q³=11664;   ||X||₂=16 sqrt(q³)=432.

Scalar 16 does not change geometric price. All three nontrivial bipartite cuts of X₀ have rank n=81 and Smith nonzero factors all1: rows have nonempty pairwise disjoint column supports, all coefficients1, and we can extract an n×n unit minor. For X, all invariant factors are16.

For color1 use the nonlinear family

    Z₁(M,N,x,z)=M_AB⊗z_C + x_A⊗N_BC,

where M,N are arbitrary integral n×n matrices and x,z arbitrary local vectors. For color2 use a different moving wire family centered at A,

    Z₂(M,N,y,z)=M_AB⊗z_C + N_AC⊗y_B,

with tensor axes regrouped to the same placement. Every individual term is a two-site matrix of rank≤n with a vector at the remaining site. Its geometric value is ≤log n, independently of direction and integer coefficient sizes. The full flat sum law gives for either family, whenever nonzero,

    F(Z_i) ≤ log n + w log2,   w=3/2 (equilateral half-perimeter).

Each family admits full rank n on EVERY nontrivial cut, with unit Smith factors. For Z₁ take M=I_n, N=diag(0,1,...,1), x=z=e₀. Its nonzero entries are (i,i,0) for 0≤i<n and (0,j,j) for 1≤j<n. This gives an explicit unit minor at all three cuts:
* A or B row i: select the column corresponding to the other row i and C=0;
* C row j≥1: select column (A=0,B=j); C row0 select (A=0,B=0).
The selected minors are identity. Z₂ is the site-permuted version (exchange A and B); same conclusion. Call these concrete tensors Z₁*,Z₂*. Thus the two color-dependent low-geometry bounds are compatible with exactly the anchor's full rational and mod-prime cut ranks. This is essential: we are not replacing full multileg geometry by a convenient flattening lower bound.

## 3. Source-derived signed normalization with arbitrary moving matrix/vector choices

For each color there are n² eligible edges to enumerate all AB matrix units E_ab, plus one dedicated edge. Give each color-j edge a pair of matrix labels M_e,N_e for its two wire terms. On the n² ordinary edges let M_e run through all E_ab and set N_e=0. On the dedicated edges let (M_e,N_e) realize scalar multiples of (I_n,diag(0,1,...,1)) from §2; specify the scalars for the rank audit below. Choose the two dedicated edges disjoint (e.g. parameters at path edges0 and3, of opposite colors). All edge labels are fixed public data independent of selected failure flags.

For each color l and each wire term k, recursively form row matrices A_i^{l,k}: provisional A_0=0, and on consecutive edge e=(i,i+1),

    A_i^{l,1}+A_{i+1}^{l,1}=p_l^m M_e if e has color l, otherwise 0,
    A_i^{l,2}+A_{i+1}^{l,2}=p_l^m N_e if e has color l, otherwise 0,

with p_1=2,p_2=3 and m=27. All are explicit integer recurrences. At column j use e_j at the singleton site of every wire term. Thus provisional W^0_{ij} is the sum of the four corresponding two-site matrix × single-site vector tensors. Let Y=Σ_{i,j} W^0_{ij}, known directly from the first-stage complete index domain. Add the alternating-kernel correction

    W_{ij}=W^0_{ij}+1_{j=0}(-1)^i (X−Y).

Because the row path is odd, the alternating sign sum is1, and Σ W_{ij}=X. Every complete adjacent edge has sign sum0, so this arbitrary 3-tensor correction disappears on every rectangle using a union of a color's complete eligible edges, regardless of column flags. We never select a successful candidate or evaluate any actual final Q bit to construct W. The weights may be huge and signed; the small norm belongs to the **aggregate** X, not individual labels. This is the intended source normalization.

For an actual first-failure rectangle of color l, row sum over complete edges and column sum factorize. Its genuine aggregate is

    T_l = p_l^m [ M_sum ⊗ z_sum + N_sum ⊗ x_sum ],

with appropriate color-specific site grouping, M_sum,N_sum sums of chosen edge matrices, each singleton vector the sum of selected e_j (the second term at A or B as dictated by color). The other color terms and arbitrary kernel correction vanish. Therefore the actual nonlinear geometric bound is F(T_l)≤log n+w log2 and each block entry divisible by p_l^m, independent of unknown flags. Both left matrix data and singleton vectors can move. Every ordinary edge with M_e=E_ab and one selected column j realizes the tensor coordinate unit E_ab⊗e_j scaled by p_l^m, with other rectangle empty to ensure disjointness; hence the full additive lattice of allowed T_l spans p_l^m times the entire integer tensor lattice. The two block lattices sum to the full lattice (coprime scales), so the G1497 fixed bounded-geometry sublattice approach cannot replace these nonlinear bounds.

## 4. All flattening Smith profiles can be compatible with the forbidden decomposition

To make the distinction stronger than merely comparing loose rank upper bounds, fix integers u,v with 2^m u+3^m v=1 by Bézout. Set the dedicated color1 edge's matrix pair to 16u(I_n,diag(0,1,...,1)), and the dedicated color2 edge's to 16v times the same pair, as used in §3. Selecting these two disjoint row edges and common column0 is an admissible actual simultaneous rectangle pair; its actual aggregates are

    T̂₁=16u 2^m Z₁*,   T̂₂=16v 3^m Z₂*.

These tensors have, at EVERY cut, all n nonzero Smith factors equal to |16u2^m| and |16v3^m| respectively. Now compare hypothetical ordinary tensors

    U₁=u2^m X,   U₂=v3^m X.

They have exactly those same Smith profiles at every cut (hence over every prime and precision, and all tensor powers), same integer-content divisibilities, and DO satisfy U₁+U₂=X. The actual allowable T̂_i instead satisfy the low true multileg flat price, while U_i have F=F(X)>log n+w log2 because they are nonzero scalar multiples of X. Therefore no argument based only on any or all cut Smith/rank profiles and coefficient divisibility constraints of these blocks (even the jointly attained exact profiles) can contradict the proposed equality. This does not claim that arbitrary polynomial identities or determinants involving full tensor entries, or the simpler source parity proof, cannot distinguish. It specifically evades the single flattening determinant mechanism from earlier two-site constructions and its extension retaining all marginal cut Smith profiles. The geometry uses two different moving wire structures at the different primes, and their lower price is invisible to these cut profiles.

## 5. Genuine simultaneous A1 amplification

Under the all-failure hypothesis X=T₁+T₂. For integer power N group all ordered products in its expansion by k, number of T₁ factors. Each term has geometric value ≤N h₀ where h₀=log n+w log2, by multiplication. The full flat sum rule gives for each type its upper bound N h₀+w log binom(N,k); summing types adds O(log(N+1)). At p=2 discard every type with k≥ceil(N/5), which is entrywise divisible by 2^{m ceil(N/5)}. At p=3 discard every type with N−k≥ceil(N/5), preserving congruence modulo 3^{m ceil(N/5)}. These are two different actual integral local approximants from the same anchor and same source block decomposition. For either retained sum Y,

    limsup F(Y)/N ≤ log81 + (3/2)log2 + (3/2)h(1/5) ≈ 6.1849 < log729 ≈ 6.5917,

where h is binary entropy and the bound is interpreted when Y is nonzero. The strict inequality holds with room independent of growing dimensions n^N; no free type multiplicity or false endpoint powering. The normalized common-precision sum is

    (27/5) log6 ≈ 9.6755 > log11664 ≈ 9.3643.

Moreover each individual contribution is below even the stronger ℓ² global budget cited from the adelic comparison: (27/5)log2<log432 and (27/5)log3<log432. So the strict arithmetic excess here genuinely needs the simultaneous prime budget, not a single-place A1 comparison even with ℓ². (This is a statement about the chosen arithmetic budget, not necessity of arithmetic: even the ordinary full-flat sum envelope already gives F(T₁+T₂)≤log81+3log2=log648<log729. The separate graph parity argument also remains valid.)

Primary source: [Eto arXiv:2612.39031v1](https://arxiv.org/html/2612.39031v1), Definitions 3.1–3.2 and Theorems 3.4–3.5 for binary wire values, placement grouping, multiplication and full sum law (equilateral w=3/2); Definition 5.2(b) for genuine simultaneous A1; Proposition 5.16 for the reported adelic comparison's stronger ℓ² estimate. These sections were rechecked directly. Fix one homogeneous flat satisfying A1 (as supplied by the cited existence input); the numerical geometric evaluations and bounds above hold for every such flat. We use the actual A1 inequality on X and do not assert it follows from arbitrary preflat axioms or from individual cut ranks. In its stated uniform-power form the hypotheses above imply normalized precision sum at most log||X||₁, contradiction. Hence at least one actual first-stage candidate passes both Q checks. This applies before any successful index is selected.

## 6. Scope: a genuine multileg advance, and remaining independence gap

The construction demonstrates a source-derived signed family where the simultaneous geometric contradiction cannot be reduced to fixed-linear aggregate lattices or even exact full-cut Smith profiles plus divisibility information. Different primes admit different wire-geometric savings which are genuinely multileg; no common determinant/rank profile substitute derives the contradiction from those bounds. The source uses arbitrary public rectangle flags and independent first-stage witness choices, not posthoc weight on a known success. The alternating kernel permits an independently determined high-geometry anchor beyond the low-family sum envelope. In particular this q=9 calibration can be proved with the full-flat sum axiom alone, without the A1 arithmetic step. ROOT1511 and Z1509 have stronger entropy/precision gaps where the simple sum envelope does not already give the contradiction. However its allowed first-failure blocks remain very special (unions of matched-edge rectangles), and their odd-path parity already proves a simpler feasibility theorem. It is not an independence proof or evidence arbitrary ordinary E proof literals have the required rectangle/fiber geometry. The actual unresolved step is deriving an independently normalized multileg source weight and low-geometric prime-block estimates from arbitrary hypothetical ordinary collapse premises, preserving genuine actual Q/selector information. G1489 supplies mapped residual routing once such bounds exist.

Finite Python controls check the concrete q9 anchor, full unit minors for both wire templates, exact Bezout/profile compatibility, symbolic source normalization and edge recurrence on reduced explicit rectangle instances, and strict numeric inequalities. Native source uses prior exact E1470/ROOT1503 grammar; no full new q9 candidate replay or new Lean object-theory theorem. No commit/push.
