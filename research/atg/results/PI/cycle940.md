# PI940 — A provable local Segre certificate versus unbounded rank lower statements

Motivation: Patrick asked how much ATG contributes. G938 and Z939 examine actual tensor and algebraic rank/inverse statements. The following elementary bounded proof gives a contrast: local defining equations of the Segre variety are sufficient for actual rank-one decomposition already in V0 over each separately fixed finite field. This does not require PHP, general tensor solving, or any omitted trace; it clarifies why variable-rank and full-network theorems are different.

Fix a standard prime p and an explicit order-three tensor T(i,j,k) of arbitrary number-sort dimensions a,b,c over F_p, one-hot residue fields; equality, multiplication and fixed scalar inverse use finite tables/bounded formulas. Let Segre(T) say all 2×2 minors of the 1-versus-(2,3) and 2-versus-(1,3) flattenings vanish (two families suffice). Define RankAtMost1(T) as existence of explicit three finite factor vectors u,v,w with T_ijk=u_i v_j w_k at every valid entry. These are true standard algebraic equivalents, and provably equivalent in V0.

Forward RankAtMost1⇒Segre is local: every minor cancels by commutativity and associativity in the fixed field. Reverse, if T is zero choose zero vectors (handles empty dimensions). Otherwise use bounded minimization to select an actual nonzero pivot T_{i0,j0,k0}=s, s≠0, with known inverse s^-1 table. Comprehend
    u_i=T_{i,j0,k0},
    v_j=s^-1 T_{i0,j,k0},
    w_k=s^-1 T_{i0,j0,k}.
The first flattening minor with rows i,i0 and columns (j,k),(j0,k0) gives
    s T_{i,j,k}=u_i T_{i0,j,k}.
The second flattening minor on slice i0 with rows j,j0 and columns (i0,k),(i0,k0) gives
    s T_{i0,j,k}=T_{i0,j,k0}T_{i0,j0,k}.
Multiply by inverse to derive T=u⊗v⊗w. All operations are bounded-number field comparisons and pure comprehension, no unbounded sums or row elimination. Thus V0 provably constructs an actual decomposition on the rank-one Zariski locus, not merely standard closure equivalence.

For an arbitrary **matrix** M, the fixed-standard-r variant holds over V0: suppose there is a supplied nonzero r×r minor P and all (r+1)×(r+1) minors vanish. The r fixed determinant polynomial and adjugate are finite expressions, no variable counting. Let U consist of the designated r columns, V=P^-1 times the designated r rows (compute fixed r sums). Use bordering (r+1) minor on a nondesignated row/column to show M_ij=U_i V_j by fixed block determinant identity; designated row/column cases follow the finite adjugate inverse. All factors by comprehension and local bounded checks. This is the usual determinantal rank witness for exact fixed rank r with supplied pivot. No generic rank-r CP decomposition of tensors from flattening minors follows.

The standard rank-one Segre and determinantal identities are classical known facts (e.g. [Sturmfels et al., *Invitation to Nonlinear Algebra*, Chapter 9](https://math.berkeley.edu/~bernd/gsm211.pdf)); this is an elementary proof-scope control, not a novelty or independence claim. It shows algebraic geometry becomes a source of independence only when the **actual global witness** requires more than bounded local construction (arbitrary rank, variable-size determinant, long contraction), not merely because one uses geometric terminology. This pairs conceptually with G938 actual nonstandard diagonal rank compression and Z939 actual inverse/contraction reversal. No full theorem on secant ideal generators or real/complex fields asserted.
