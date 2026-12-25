# G535 — Sparse monomial gate libraries: exact degree-(2,2) optimum

The input is a finite h-tag Boolean cube. This is pure feature geometry for PI210's genuinely forced monomial output coordinates if that separate native construction's hypotheses hold. No claim about arbitrary native computation, PV proof representation, or full-stage satisfiability.

## 1. Union coverage is the exact composition dimension

A library L of distinct nonempty subsets of [h] contains each singleton (independent tag coordinates) and optional gates C of size ≤d, with coordinate function x_C=∏_{i∈C} x_i. Constants are available free. On Boolean tags x_i²=x_i, so all degree≤b monomials in library coordinates evaluate as x_U, where U is a union of at most b library members, including the empty union. Denote the set of such unions by U_b(L). Its full-cube feature rank over any field is exactly |U_b(L)|: elementary subset zeta evaluation at characteristic masks is triangular (choose an order by cardinality then arbitrary tie-break), diagonal one. No repeated gate coordinate supplies any extra dimension. Consequently full coverage up to min(bd,h) is equivalent to literal union coverage of every subset up to that size, not only to an upper degree bound.

For observed success tags missing f points of the full cube, if f<2^(h−min(bd,h)), the same rank |U_b(L)| holds. Indeed every nonzero multilinear polynomial of degree at most q has support≥2^(h−q) over every field (split on one coordinate; if the coefficient of that coordinate is nonzero, at least one of the two evaluations differs from zero above each nonzero coefficient evaluation, and induct using degree q−1; if zero, double the support on h−1 variables). Thus no nonzero linear combination vanishes on all observed points. This also makes missing monomial coverage a strict relative-span deficiency under the stated erasure threshold. At larger erasure counts one must calculate actual observed rank; an incomplete library might then span all restricted degree≤bd features.

## 2. General top-layer lower bounds

Let h≥bd, b,d≥1, and let s count library members of size exactly d. To cover every bd-element subset as a union of ≤b members of size≤d, it is necessary that each bd-set contains b pairwise disjoint selected d-sets partitioning it. Two finite counting consequences are

    binom(s,b) ≥ binom(h,bd),
    s ≥ b binom(h,d)/binom(bd,d).

For the first, each collection of b distinct d-sets generates at most one bd-set; for the second count incidences of chosen d-sets contained in bd-sets, at least b per target. Both can be sharpened by using the actual number of disjoint b-tuples in the chosen d-uniform hypergraph; exactly counting those tuples is a necessary capacity check, not sufficient because several can cover the same bd-set. For d≥2 include h mandatory singleton coordinates in any lower bound for total library size. Lower layers may require additional gates; the top condition alone need not ensure lower coverage for a non-downward-closed library.

## 3. Exact optimum for b=d=2 and h≥4

Let the library consist of h singletons and a selected simple graph G of two-element sets. Let H be the complementary graph (omitted pairs). Then all subsets of size≤4 are covered by at most two selected members **if and only if**

    H has no triangle and has maximum degree≤2.                      (3)

Necessity: an H triangle leaves no G pair among its three vertices; the three-set cannot be a union of two singles or any allowed pair plus single. An H vertex of degree≥3 can be put with three omitted neighbors into a four-set in which that vertex has no incident G edge, preventing a partition into two G edges.

Sufficiency: 1- and 2-sets use singles; 3-sets contain a G edge since H is triangle-free, so use pair plus single. A four-set must have disjoint G edges. Otherwise its G edges are pairwise intersecting. Any family of pairwise-intersecting two-sets is contained in a star or a triangle: if two edges meet at a, either all edges contain a or a third not containing a must join their other endpoints b,c, forcing all edges in that triangle. Empty or singleton edge families are already contained in a star. If contained in a star, the other three vertices form a triangle in H. If contained in a triangle, the fourth vertex has degree three in H within this four-set. Both contradict (3). Therefore the required two disjoint edges exist.

With h≥4, |E(H)|≤h by degree sum, and deleting exactly an h-cycle realizes equality (triangle-free and degree 2). Hence the exact minimum selected pair-gate count is

    binom(h,2)−h,

and the exact minimum total nonconstant library coordinates (including h independent bits) is binom(h,2). All optimal omitted graphs are disjoint unions of cycles of length≥4 on [h], by degree sum equality. This is an exact sparse construction, saving h pair gates relative to all degree≤2 gates; it is only a linear savings, not a subquadratic construction. For h=1,2, singles alone suffice, and for h=3 exactly one pair plus three singles suffices. These exceptions do not use the four-set argument.

On PI210's actual successful tags, if h≥4 and fewer than 2^(h−4) holes are present, the above minimal library realizes all degree≤4 feature dimensions binom(h,0)+...+binom(h,4), already with only binom(h,2) nonconstant forced coordinates. A smaller degree-2 monomial library cannot realize that span by degree-2 products under the same hole bound. This is optimal **within this class of explicit monomial-coordinate libraries**, not among arbitrary Boolean output features or gate encodings. The chosen pairs admit literal AND clauses using the independent tags, so they may replace the all-pairs list when PI210's native width, positive witness extension, and ordinary-clock guards are separately verified with the resulting exact number of names; this report does not independently compile those native clauses.

## 4. Finite controls

`experiments/library535.py` enumerates all pair graphs h=1..6, comparing exact union coverage with (3), minimum counts, and optimum cycle decomposition. It also tests exact support-derived dimensions and observed rank under small erasures over F2,F3.

Control result: `graph library enumeration=33867; pair minima h=1..6=[0, 0, 1, 2, 5, 9]; optimum degree-two omitted graphs=75; rank/erasure=150`.
