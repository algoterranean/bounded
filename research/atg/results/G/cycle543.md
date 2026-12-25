# G543 — Exact sparse pair libraries at arbitrary composition degree, and native unary width

Finite combinatorics extending G535 and PI210. Library contains the h independent singleton tags and selected pair AND gates; degree-b products of these coordinate bits are considered. Assume integers b≥2,h≥2b. No arbitrary gate basis or proof/source representation is assumed.

## 1. Top matching is exactly coverage

Let G be the selected pair graph on h vertices, H its complement (omitted gates). By G535 a 2b-set must be partitioned into exactly b selected pairs; hence full tag monomial coverage through degree 2b requires a perfect matching in G[W] for every 2b-set W. Conversely this top condition suffices: extend any smaller target U to 2b-set W and take its perfect matching; intersect each matching edge with U, dropping empty intersections, keeping either the selected pair or its singleton. These ≤b library members cover exactly U.

Necessarily maxdeg(H)≤2b−2, since a vertex with 2b−1 omitted neighbors is isolated in the corresponding 2b-set. Thus

    |E(G)| ≥ binom(h,2)−h(b−1).                                     (1)

We give a constructive sufficient condition achieving this lower bound on infinitely many h for each fixed b.

## 2. A sufficient omitted-graph condition

Suppose H has no triangle, no (not necessarily induced) K_(3,3) subgraph, and maxdeg(H)≤2b−2. Then the top matching condition holds.

Proof: if some W of size 2b lacks perfect matching, take a maximum matching of G[W]. Its unmatched vertices are independent (otherwise that edge augments the matching). Since H is triangle-free, no independent set in G[W] has size 3. Even cardinality and failure of perfection imply exactly two unmatched vertices u,v; they are nonadjacent. Every other vertex is adjacent to at least one of u,v, otherwise these three are independent.

For each matched edge ab, it is impossible that a is adjacent to u and b adjacent to v, or the reversed assignment (replace ab by the two indicated edges). Because each endpoint is adjacent to at least one unmatched vertex, this implies both endpoints attach solely to u, or both solely to v. Partition W into U containing u and both endpoints of every u-type edge, and V similarly. Both sets have odd positive size. There is no G edge crossing U,V: edges involving u or v are forbidden by the types, and an edge a--c between u-type and v-type matched endpoints permits augmentation by u--a'--a--c--c'--v, where a',c' are their distinct partners. This adds one matched edge in the usual remove-two/add-three replacement. Hence H contains the complete bipartite graph U×V. If either side is a singleton, that vertex has H-degree≥2b−1, impossible. Otherwise both odd sides have size≥3, giving forbidden K_(3,3). Contradiction. This proof uses ordinary finite matching only, not a characterization assumed of arbitrary G.

## 3. Explicit extremizer for h sufficiently large and even

Put D=2b−2 and h=2M, with M>2^D. On disjoint left/right copies of Z/MZ let H include edges (i,left)--(i+s,right) for s∈{1,2,4,...,2^(D−1)}. It is bipartite, D-regular and simple. Distinct ordered nonzero differences between offsets are distinct over integers: for positive difference 2^a−2^c, a>c, the largest dividing power of 2 gives c and its odd quotient gives a−c. Negative differences follow by sign. Their absolute values are <2^(D−1), so distinct differences remain distinct mod M. A four-cycle would equate differences of offsets between the same two left vertices using two distinct right vertices, impossible. Thus H has no C4 and hence no K_(3,3). By §2 its complement covers all degrees through 2b, attaining (1).

Consequently for every fixed b≥2 and even h=2M with M>2^(2b−2), the exact minimum nonconstant library size is

    h+binom(h,2)−h(b−1) = binom(h,2)−h(b−2).

The bound is intentionally sufficient, not a necessary threshold. For b=2 the sharper G535 covers all h≥4, including odd. For any h≥2b, if a feasible omitted H is D-regular, it attains the lower bound; we do not claim that such H exists for every h,b. This is only a linear-in-h gate saving for fixed b, not a subquadratic construction. Each such library realizes precisely all monomials of degree≤2b, with rank Σ_(j=0)^(2b) binom(h,j) on actual successful tag samples whenever there are fewer than 2^(h−2b) holes (PI210/G535).

## 4. Exact unary raw cost optimality when a regular extremizer exists

Use D536's actual direct binary AND clauses for each selected edge ij, with fresh gate name z:

    (-z ∨ x_i), (-z ∨ x_j), (z ∨ -x_i ∨ -x_j).

A literal on name v consumes 3v+6 raw bits and a clause adds 6; therefore every pair gate costs 9z+6(x_i+x_j)+60 raw bits. Each independent tag unit costs 3x_i+12. Assign the h tags and J=|E(G)| gates the consecutive fresh names m+1,...,m+h+J, in any order (allow interleaving and permutation); no extra names. Then total unpadded unit-plus-gate raw length is exactly

    W(G) = Σ_i [3+6 deg_G(i)] x_i + 9 Σ_e z_e + 12h + 60J.           (2)

Every feasible graph has deg_G≥h−1−D=h−2b+1≥1, so all tag coefficients in (2) are ≥9, equal to or larger than each gate coefficient. Sorting positive name weights oppositely to names minimizes the linear sum: swapping a larger coefficient assigned a larger name with a smaller coefficient assigned a smaller name weakly decreases cost. Hence for any feasible graph, tags may optimally take first h fresh names (then assign larger degrees to smaller names), and gates the next J names. Any D-regular omitted graph attains minimum J_* in (1) and simultaneously minimum every tag coefficient c_*=3+6(h−2b+1). Even if tags had unequal degrees under another graph, the sorted tag-name sum is at least c_* Σ_(i=1)^h(m+i); gate-name sum is at least Σ_(j=1)^(J_*)(m+h+j), by J≥J_* and nonnegative old maximum m. Constant clause cost is at least 12h+60J_*. Thus a regular extremizer minimizes the exact raw width even among every feasible differently numbered selected pair library in this consecutive-name class:

    W_min(m,h,b)=c_* [hm+h(h+1)/2]
               +9[J_*(m+h)+J_*(J_*+1)/2]+12h+60J_*.

A fixed optimal graph and tags-first naming give this same minimum simultaneously for every actual old maximum m; prebudgeting at m≤U can use W_min(U,h,b). Compared with all pairs, omitted count q=h(b−1), the saving equals

    6D Σ_(i=1)^h (m+i) + 9 Σ_(j=J_*+1)^binom(h,2)(m+h+j) + 60q.

This is exact unpadded new raw clause length, not a guarantee of minimum canonical target width after cut balance and exact tautology residue. D536 places gates in a known block and accounts for unit partition, fixed target widths, actual original Q, explicit eligible width threshold, and original verified posttests. Uniformly shorter gate block helps the prebudget but these guard inequalities must still be separately satisfied. There is no comparison to arbitrary alternate gate gadgets, repeated tags, nonconsecutive reused names, or arbitrary machine running time.

## 5. Finite control

`experiments/library543.py` checks actual serialized clause length via baseline Track_A cnf, all graph top matching and sufficient-condition comparisons for h≤6, explicit cyclic regular layouts for b=2,3,4 (the stated charged construction), and matching/cost checks. Symbolic proof in §2, not exhaustive enumeration at unbounded h.

Control result: `graphs=66624 sufficient=7751 feasible=26801; cyclic sampled matchings=900; exact serialized cost checks=940`.
