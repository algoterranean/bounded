# P793 targeted manuscript revisions (proposed, no overwrite)

These are proposed local replacements for PMM_Trace_Independence.tex, independently audited in P793. The original remains unchanged.

1. **In the switching proof, replace the delimiter-constant sentence and display** (immediately after the sentence bounding retained indices by rs) with:

For a fixed graph, write m for the total number of retained indices across the s lists. There are at most binom(m+s-1,s-1) possible length vectors, at most k^m layer-index sequences, and at most (Jr)^s choices of child labels and edge positions. Since k≥1, summing over m≤rs gives

    (Jr)^s sum_{m=0}^{rs} binom(m+s-1,s-1) k^m
    ≤ (Jr)^s k^(rs) binom(rs+s,s)
    ≤ (2Jr)^s(2k)^(rs).

This is a concrete bound on the number of advice descriptions; set C_1=2 in the subsequent incidence count.

2. **Add directly after the CHOPRS comparison**:

Their Lemma 56 already proves common evaluation of decision-tree inputs to an arbitrary oracle under regular, limited-independent coordinate restrictions; this is not just a theorem about reducing the outputs separately. Its restriction distribution does not in general preserve permutations. Nor can the BIP one-disjunction result alone give the needed common evaluation by simply taking a union bound: sequential evaluation then costs a factor J in query height, potentially larger than the number of matching layers. Our lemma retains the graph distribution, resolving each selected child separately with a J^s advice factor, which avoids this query-height loss. Thus the contribution is the matching-promise adaptation, not the general local-oracle principle.

3. **Optional circuit-theorem corollary** (after its proof): For every fixed c,D there is epsilon(c,D)>0 such that the same obstruction holds when additional arbitrary gates have fan-in at most N^epsilon(c,D). Use epsilon≤min_{i<D} delta_i/16 in the existing recurrence. The oracle factor contributes at most N_i^(1/16+o(1)), the logarithmic factor at most N_i^(1/16) eventually, and the original switching bound N_i^-s_i/2 still holds. Do not extrapolate this fixed-depth/fixed-size-exponent strengthening to arithmetic grants with fixed positive-power fan-in independently of witness complexity.

4. **PI-191 boundary if mentioned**: There are standard-equivalent positive full-trace formulations quantifying over all ordinary polynomial exponents, for which the fixed quadratic trace sentence follows inside V^0 by choosing exponent two and unpacking a supplied clock certificate. The unguarded such formulation also asserts existence of potentially enormous numerical clock witnesses; it is not the ordinary SAT decision sentence. The main theorem concerns the native fixed quadratic positive trace statement and does not establish general P≠NP independence or its conventional formalization. Avoid introducing an unaudited guarded all-exponent version without its proof.

