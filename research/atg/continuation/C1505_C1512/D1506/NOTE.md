# D1506 — Proof-DAG-specific violation contexts and signed routing across genuine ordinary cuts

## D1506.1. Actual congruence proof, not arbitrary literal ordering

Fix a hypothetical finite equational-collapse derivation P of 0=1 from a ground instance list of L1469's ordinary E theory (all relevant ordinary PV axioms and fresh Skolem mixing). Its actual derivation DAG uses premise, reflexivity, symmetry, transitivity, and congruence f(t₁,...,t_k)=f(u₁,...,u_k) from argument equalities (substitution instances already ground). If inference form differs, expand into these usual rules before defining depth. Candidate structures Ω may be standard actual native expansions or arbitrary total separating algebras interpreting the occurring old and fresh symbols; they need not satisfy every premise, but 0≠1. For each actual proof node v, let δ_v(ω)=1 iff its two term values in that candidate differ.

At a violated transitivity node at least one of its two child equalities is violated; at a violated congruence at least one argument equality is violated (same function map). Symmetry propagates its unique child. Reflexivity cannot be violated. These facts hold for ordinary abstract algebras, not merely standard arithmetic or actual trace semantics. Starting at violated root, route to the first violated child among the first k−1, with last child default. No need to test the last because violation propagation guarantees it if all others agree. Route ends at actual violated literal premise. Lean ProofRouter.lean checks transitivity and arbitrary arity congruence violation and exact list routing facts, including default-last. No full object-PV noncollapse proof.

For node v of arity k with ordered children c_i, edge mask for i<k is δ_{c_i} ∏_{j<i}(1−δ_{c_j}), and final edge mask ∏_{j<k}(1−δ_{c_j}). These sum identically to 1 even as formal Boolean polynomials, no independent-source-comparison assumption. Unary edges cost no comparison. Propagate root mask1 through this graph, merging paths by addition. Premise masks P_j obey the exact actual source identity

    Σ_j P_j=1,     δ_j P_j=P_j,     hence 1=Σ_j δ_j P_j.

All evaluations here are on the actual separating candidate expansions; formal Boolean polynomials may evaluate differently on arbitrary inconsistent comparison assignments, where only the mask-sum identity is unconditional. This is a context-complete signed moment test extracted from P itself rather than all possible literal residual contexts or arbitrary "first failure" ordering.

## D1506.2. Degree and algebraic branching program bounds from proof graph cuts

First k−1 tests per node cost ≤k−1, with exact edge degree min(i,k−1) for 1-based child index i. Thus

    D(P)=max over root-to-premise paths Σ_v(k_v−1)

bounds polynomial degree in actual proof-node violation indicators (or separately copied formal symbols). This can be substantially below number of literal premises on balanced proof graphs. It does NOT bound algebraic degree in raw witness bits/code: a single comparison may compute arbitrary old FP functions of the entire source, or encode a high-degree test. A sign cancellation theorem for bitwise local source predicates does not automatically apply. If a signed normalization annihilates each δ_j multiplied by every actual path monomial of its appropriate degree, it annihilates the primitive anchor by the exact identity. Using just the actual ABP P_j avoids searching arbitrary possible contexts (still not an efficient arbitrary-source moment oracle).

Layerize the proof by route step, retaining early premises as terminal self-stuttering states (not a new proof inference). At each level l the frontier consists of possible current nodes; masks sum to 1; each actual candidate visits exactly one violated node. Treat comparison variables at different proof layers as independent *formal copies*. Then leaf masks are algebraic branching program polynomials, product of sparse layer transition matrices. Splitting early and late formal variables at any cut l gives

    P_j=Σ_{v in frontier_l} Prefix_v · Suffix_{v,j}.

Accordingly the formal coefficient tensor flattening at that cut has rank ≤ frontier width over every field (integer factorization itself is exact), independent of number of root-leaf paths. This is an explicit source-graph algebraic complexity bound on proof-context polynomials. It does NOT imply the same rank for arbitrary pullback to candidate labels: actual comparisons across layers may read the same full code, witness, or record, and identifying those evaluations is a synchronized contraction (E1494/ROOT1495). No free map from collapsed marginal metadata claimed. The tool verifies formal layer-cut factorization and rank on the actual proof-example graph.

## D1506.3. Genuine derived-equation cut ATA condition

At each route layer/cut, let A_v(ω) be prefix mask indicating the actual candidate is routed to v. Each visited node is violated; these masks partition Ω, as does any genuine stopping cut intersecting every route. With common signed placed tensor weights W_ω and nonzero anchor X=Σ W, derive

    T_v=Σ_ω A_v(ω) W_ω,     X=Σ_v T_v.

This is a proof-specific partition into ACTUAL derived equation residuals, not arbitrary literal first-failure order. G1489's one-sided tuple labels allow each complete powered type to be erased by one integral row map from the corresponding violated cut-node discrepancy: for a type with at least one occurrence of chosen v, the actual value tuples on v differ. Retain all candidate sequences/ordered type products, and route tag block sign-corrected to anchor. No need to expand every cut block through lower proof edges (which could destroy cancellation). Choosing a cut with source-derived low-rank/high-valuation bounds could be easier than every literal premise.

For two-site rank flat, if actual cut blocks have rank≤r_v and v_p(T_v)≥a_{p,v}, discard types with Σ n_v a_{p,v}≥b_{p,N}=ceil(β_p N). Integral congruence modulo p^b holds under the proof-collapse hypothesis. Their retained rank is bounded uniformly by the generating function for any 0<θ_p<1:

    rank(Y_{p,N}) ≤ θ_p^{−(b_{p,N}−1)} (Σ_v r_v θ_p^{a_{p,v}})^N.

Proof: weighted count by ordered products (rank submultiplicative and sum-subadditive); every retained type has valuation estimate ≤b−1. Thus a simple strict-source criterion is θ_p^{−β_p} Σ_v r_v θ_p^{a_{p,v}} < rank(X) at each selected p, and Σ β_p log p > log||X||₁. This is ROOT1479/G1489 simultaneous A1 type-discard applied at proof-graph cuts, not separate local feasible matrices with no common anchor. The number of levels is finite in P; can compare these cut certificates using actual source-derived block bounds. Do not naively optimize arbitrary graph vertex-cut costs: the first-hitting prefix aggregate of a node in a general overlapping cut can depend on which other nodes stop earlier. Layer cuts are unambiguous; proof-tree antichain cuts also avoid shadowing. The missing theorem remains a noncircular source construction satisfying a strict inequality at SOME actual cut for every alleged proof; not established.

## D1506.4. Exact signed route-choice lattice on actual violated paths

Instead of a fixed first-child route, allow a candidate to route along ANY path of actual violated proof nodes. Let R(ω) be reachable violated cut nodes (or literal leaves). Under the hypothetical collapse it is nonempty. Permit integral signed splits α_{ω,v}, supported on R(ω), with Σ_v α_{ω,v}=1. Choose baseline v₀(ω)∈R(ω). Then ALL possible cut block aggregate vectors form affine lattice

    T^0 + span_Z { W_ω ⊗ (e_v−e_{v₀(ω)}) : v∈R(ω) }.

This is exact: any integer split differs from baseline by those elementary transfers; conversely each transfer adjusts its two coefficients without changing candidate data, actual code, proof, or global normalization. Thus one can formulate source proof-path signed normalization as a linear transfer problem in the actual block coefficient arrays; no hidden averaging over candidate codes or assuming new witnesses. The overlap graph on cut nodes connects two when a candidate with nonzero weight can route to both. Total tensor mass of each connected component invariant; isolated block is forced. If scalar weights are units along a spanning tree, arbitrary integral scalar transfers with fixed component total are possible; general matrix-valued weights constrain transfer directions by the exact lattice. Can test modular lattice feasibility with Smith machinery, but exact source evaluations may be expensive and linear normalization alone does not manufacture a strict geometric bound (ROOT1503 primitive slice).

Signed splits still support G1489 erasure: choose one actual violated path to each target with nonzero coefficient. After tensor powers, a term specifies a sequence and allocation choices; each coefficient product contributes to one cut-node type. For a chosen type node v with positive count, at least one sequence coordinate has permitted violated route to v; its actual tuple discrepancy therefore contains the correct signed tag block. An integral row extraction map can send this block with coefficient equal to the total allocation multiplicity for that sequence/type, thus preserving the whole type sum despite signed splits. Multiple paths may merge; coefficient magnitude and map computation are not bounded for efficiency, and A1 on the erased anchor here does not charge map heights. This is an exact representation/routing of already established cut block sums, not a proof that the desirable sums exist.

## D1506.5. Actual source calibration: first-failure cancellation need not survive ANY violated proof path

Native source data are read from original ROOT1503 NativeMoment.log: two initial distinct complete-pair actual Hyes tautology witness bits a,b; later original Q checks pass iff a=0, b=0, ab=1 respectively (all four actual initial traces/YES witnesses valid, no all-pass row). Consider a concrete valid old equation derivation from corresponding ground equations A=0, B=0, AND(A,B)=1 and ordinary AND(0,0)=0. Derive AND(A,B)=AND(0,0) by congruence, then =0 by transitivity, symmetry 0=AND(A,B), and finally 0=1. This is an actual syntactic congruence DAG on old bit/selector operations. The equality failure truth table agrees exactly with actual native source flags in this fixture; we do NOT assert a newly proved ordinary PV conversion of these Q predicates to those equations, or that this fixed-code proof is a proof of literal variable-code independence.

Use ROOT1479's signed actual table with m=14:

    W00=3^m Q, W01=(4−2^m)P+(9−3^m)Q,
    W10=P, W11=(2^m−1)P, X=4P+9Q,

P,Q complementary rank2 projectors. Raw ordered first-failure A block W10+W11=2^m P has strong p2 divisibility. But the candidate 10 fails A=0 while AND(A,B)=0 is TRUE; it cannot route to that premise along any violated proof path via the true derived conjunction equation. Actual reachable failed premise sets for 00,01,10 are each solely {AND(A,B)=1}; 11 can route to either A=0 or B=0. The transfer lattice therefore has only one generator (2^m−1)P(e_B−e_A). The forced isolated leaf block is

    W00+W01+W10=(5−2^m)P+9Q = −16379 P+9Q.

Its rank is 4=rank X and min valuations0 at p2 and p3. For either p, the pure type of this forced block must be retained at all positive precisions and already has full anchor rank; the simple cut type-discard inequality can never certify strict saving at the final cut for ANY signed split. Every deterministic intermediate proof-layer cut in this example has the same rank4/unit invariant aggregate. Cancellations with other blocks could in principle lower actual summed rank, but this independent rank-sum/type bound cannot establish it. This is an explicit arithmetic failure of proof-path-only signed normalization, not a failure of G1489's free first-failure routing (which may use any failed literal without respecting a chosen syntactic path).

The fixture's DAG depth4, degree bound3, layer frontier widths1,2,2,3,4. Formal cut rank checks, actual cut aggregates, and route-choice lattice exported. The proof-specific structure does give smaller controlled contextual polynomials, but can also prohibit useful raw cancellation. Thus future source-based repairs should test whether their symmetry preserves actual proof reachable failure choices or instead use G1489's more permissive routing. No general ordinary E noncollapse or independence established.

## D1506.6. Verification and replay

4 named Lean theorem declarations, propext/Classical.choice/Quot.sound only. Python validates syntactic proof rules, imports four actual original Q rows from ROOT1503, compares actual old term evaluations, verifies canonical violation route and all alternatives, exact Boolean path-polynomial identity, 80 modular formal ABP cut rank checks, 101 signed route split controls and 126 balanced synthetic proof-DAG controls (generic routing only). Exports proof_router_model.json with actual source flags/path masks/cut weights. Actual source native log from earlier independently checked original E1470 replay; no fresh native compiler needed. Pinned Lean 4.26.0 Std check and Python replay passed. No push/commit.
