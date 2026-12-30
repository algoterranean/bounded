# A2101 — Generating a checked affine separator decomposition by a tree relation kernel

Let C_i be affine-literal clauses as in A2093, with U_i the linear span over GF(2) of their literal coefficient vectors (constants do not affect boundary spans). For explicit coefficient rows, the following gives a polynomial-time basis-free generator, optimal on a recognizable zero-defect class and additive-defect approximate otherwise.

## Relation kernel and reusable exact cut calculation

Use formal direct sum V=⊕_i U_i, retaining owner coordinates, Φ:V→Σ_i U_i the sum map, N=ker Φ. Fix a spanning tree T on clause vertices; each edge e=ij contributes a relation subspace R_e consisting of common vectors x∈U_i∩U_j placed at both i and j, zero elsewhere. Over GF(2) Φ sends that relation to zero, so R_e⊆N. These edge relation subspaces sum directly: at a leaf, any relation sum zero implies its unique incident edge component zero in the leaf coordinate; delete it and induct. Thus R=⊕_e R_e has dimension Σ_e dim(U_i∩U_j), and

    Δ=dim(N/R)=Σ_i dim(U_i)−Σ_e dim(U_i∩U_j)−dim(Σ_i U_i)≥0.

Compute a maximum-weight spanning tree with pairwise weights dim(U_i∩U_j) using Gaussian ranks, minimizing Δ among such trees. Compute the explicit independent R basis and extend to N via Gaussian elimination, giving Δ retained relation vectors r_1,...,r_Δ. For any clause cut A|B, define ψ_A:N→ ambient vector space by sum of A-owned components. Its image is exactly I_A=U_A∩U_B: any relation gives equal side sums; any common vector has a representation on both sides and hence a relation. The image of R_e is zero if e lies within either side, and the full edge interface if e crosses the cut. Therefore for every cut,

    H_A = Σ_{e crossing A|B} (U_i∩U_j),
    I_A = H_A + span{ψ_A(r_j) : 1≤j≤Δ}.

This is exact, with shared global kernel correction for all cuts, not only an inequality. Dimension I_A≤dim H_A+Δ, and H_A⊆I_A. All computations use polynomial time in total explicit coefficient/literal description, no arbitrary partition search.

## Generated width bound

Root tree T; convert into a binary clause-leaf decomposition by combining each clause with its child components sequentially (or grouping neighboring branches). Every generated cut crosses edges incident to one central vertex or a single tree edge. Let H_i=Σ_{j neighbor i}(U_i∩U_j), h=max_i dim H_i. Such cut H_A has rank≤h, hence generated maximum rank w≤h+Δ. The singleton cut for any leaf clause i has I_{i}≥H_i, so any full clause-leaf decomposition's optimum w* is at least h. Trivially w*≤w. Thus

    w* ≤ w ≤ w*+Δ.

When Δ=0, every cut is exactly the sum of edge interfaces crossing it; in particular each edge cut interface equals its own edge intersection. Conversely if every tree edge cut has exact edge interface, leaf-subtree rank induction gives Σ dim U_i−Σ edge weights=dim global span, hence Δ=0. A maximum-weight tree detects this class, and then the generated width h is **optimal**. High-degree stars can have h much bigger than individual edge ranks, which is why max edge rank is insufficient. These are exact basis-free subspace relations (similar in spirit to join trees), not novelty claims for maximum spanning trees, Gaussian elimination or every bounded branchwidth class. For Δ>0 the approximate additive bound is useful only if small; no guarantee arbitrary low optimum has low defect.

Feed exact generated decomposition into A2093 numeric DP and shared local ideal certificates. Actual affine-literal clause system can have total rank huge but small generated width; exact positive witness backtracking and Gaussian gluing, or shallow negative identity size poly(N)2^{3w}, depth O(w+log N). Relation kernel correction is exact for positive defect too; solver.py implements defect-zero generated DP explicitly, while check.py verifies exact arbitrary cuts including positive defect and tiny optimal comparison. To use in native first exact solver from L2094/ROOT2103, compute and check generated decomposition before running width-budgeted DP; ordinary raw coordinate literals give exact source input, but affine projections need checked lifting and coverage. Does not infer any arbitrary proof source has bounded defect.

### Direct-sum refinement

A finest rank-zero separation of clause blocks is computable by a global basis: for each dependent input row choose its unique representation in selected independent rows. The fundamental relation contains that one nonbasis row and its selected basis support. Join owner clauses across each support. A cut with no crossing support has ψ_A=0 on every kernel generator, so λ(A)=0. Conversely if λ(A)=0 no support can cross: on the side lacking the one nonbasis row, a nonempty subset of independent basis rows would sum to zero, impossible. Hence these connected blocks yield the finest zero-cut partition; compute T,Δ,h independently in blocks and combine via zero-rank cuts. Gives max block defect loss rather than sum, e.g. many disjoint defect triangles. The refinement is checked separately in check.py (4,124 partitions over 80 random families, 12 disjoint defect triangles give total defect 12 but max block defect 1); solver.py uses the zero-defect clause tree.

## Verification

Six Lean elementary support lemmas, four axiom-free, no sorryAx; not full vector-space proof formalization. Python check.py: dense change-of-basis chains of 6,16,64 clauses, global ranks7/17/65, defect0 width2; star h=5/w*=5 despite rank-one edges; triangle Δ=1 width1; 80 random subspace families with 2928 arbitrary cuts exact versus independent intersection, 62 zero defect and18 positive, exhaustive tiny decomposition opt comparison max observed additive gap1. solver.py uses generated zero-defect binary tree to solve actual affine clause systems at ranks3,16,64 both SAT/UNSAT, width2, recovered assignment verified, rank3 exact polynomial local/whole identities (57/56 local,5 recurrences), larger numeric only. No generic arbitrary-source coverage or full original independence. No push.
