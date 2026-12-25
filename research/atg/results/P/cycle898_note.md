# P898 note — how much resource-profile coordinates omit in the finite Catalan lattice

Suppose n≥1 fixed strictly crossed generators T_i=K(s_i,t_i), where s_1<...<s_n and t_1>...>t_n. The same argument applies to the audited fixed-background top-two prime family for the two individual modular grant coordinates. P884/Rev891 Theorem 9.1 identifies actual deductive theories under nonempty finite joins and meets with nonempty antichains of intervals [l,r] of [n], ordered by containment. Their normal-form theory is the meet of the corresponding join-theories K(s_r,t_l).

For an antichain whose intervals are ordered by increasing left endpoints, both left and right endpoints strictly increase. Its selected individual-grant profile is

    (s_i,t_j),    i=min right endpoint, j=max left endpoint.

Exactly n² different individual profiles occur. For i≥j take the singleton interval [j,i] (the join of T_i,T_j). For i<j take the two singleton intervals [i,i],[j,j] (the actual meet of T_i,T_j). No other profile is possible since individual grant profile of meet is coordinatewise minimum and the generating joins give endpoint maxima. But actual theories number C_(n+1)−1. Three crossed points already produce 13 distinct deductive theories and only 9 profiles. This is about specified individual-grant spectra, NOT all computational properties.

## Exact profile multiplicities

At corner profile (s_1,t_n), n≥2, the antichain must contain both [1,1] and [n,n]: min right=1 and max left=n respectively force them. All remaining intervals must lie inside [2,n−1] to remain incomparable with those endpoints. Any antichain there, empty allowed, works. Hence EXACTLY C_(n−1) actual distinct theories have this one profile. In particular when n=3 they are T_1∩T_3 and T_1∩T_2∩T_3, distinct by P884's actual disjunctive separation. The corner fiber grows exponentially in n, while its two profile coordinates are fixed.

For i≥j, every antichain with profile (s_i,t_j) has left-endpoint set L⊆[1,j], max L=j, and right-endpoint set R⊆[i,n], min R=i, with |L|=|R|=k≥1. Pair the sorted endpoints. Because each left≤j≤i≤right, all paired intervals are valid automatically and are incomparable since endpoints strictly increase. Thus the exact count is
    ∑_{k≥1} binom(j−1,k−1) binom(n−i,k−1)
    = binom(n−i+j−1,j−1)
by Vandermonde. No restriction to strict i>j; equality included.

For all i,j including i<j, the following elementary O(n²) integer DP computes the exact multiplicity. Scan u=1,...,n, choosing membership ℓ_u,r_u∈{0,1} in the two endpoint sets, with ℓ_u optional before j, forced 1 at j and forced 0 after j; r_u forced 0 before i, forced 1 at i and optional after i. Maintain h=∑_{v≤u}(ℓ_v−r_v)≥0, starting 0 and ending 0, and add the count of each of the allowed labeled pairs. The prefix balance condition is equivalent to pairing sorted endpoint sets with l_a≤r_a at every a; equal counts at end ensure the antichain. Nothing may be counted twice because the two masks uniquely identify the interval antichain. Thus this computes exact finite profile degeneracy for every index pair. This is an indexing/description capacity result conditioned on the given generators, not an absolute axiom Kolmogorov complexity bound or computational resource bits.

Classical interval-antichain count: see Richard Stanley, *An Introduction to Hyperplane Arrangements*, p. 69 of the PDF, <https://sites.math.duke.edu/~ezra/PCMI2004/stanley.jcp.pdf#page=69>. Our weak interval [l,r] corresponds via r→r+1 to his strict pair on [n+1]. The combinatorics is classical; the actual resource-theory realization is the substantive P884 step. The 26-page manuscript Rev891 remains unchanged; this is material for a next private revision.

Finite control profile898.py exhausts endpoint masks for n=1,...,8 and verifies total Catalan, all n² profiles, corner multiplicity, closed-form upper-triangular formula and full DP.
