# PI-12 · Exact nonnegative threshold in every dimension

PI and E, cycle 11. This combines G8, E9a and an exact finite case split. [PI certificate generator and checker](../experiments/tiles.py) and [independent check](../results/E/cycle11.md).

**Theorem.** For all positive integers m,n, A_m degenerates to B_n by nonnegative real local maps with no catalyst if and only if m²≥n³. Use the coordinate convention of [G8](../results/G/cycle8.md). Each source basis column in the construction has at most one nonzero. This is degeneration in the ordinary limit. A single missing pair with m²≥n³, an invalid certificate or an opposite-direction violation would challenge the result. The necessity is G8's projected Cauchy–Schwarz bound. Restrict to m=⌈√(n³)⌉ by discarding larger labels, set n=1 directly and use [E9a](../results/E/cycle9.md) for n≥144. We prove the rest by the following finite constructions.

## Allow the cuts to move

Partition y into p rows. In each row i partition the z axis into q=m+1−p nonempty consecutive segments. Rows and segments are numbered from zero. Write C_ij for the first position of segment j, for 1≤j<q. Require each cut C_ij to be nonincreasing with i. Thus j_i(z), the segment containing z in row i, is nondecreasing with i for fixed z.

Use one label x per cell, namely x=i+j_i(z)≤m−1. Site 2 knows x,y and recovers i and j. Site 3 knows x,z and recovers i uniquely, since i+j_i(z) is strictly increasing in i. Hence both know the tile (i,j), even though its horizontal boundaries vary between rows.

This labeling is realized by local powers of a positive parameter t tending to zero. At site 2 kill x outside i,…,i+q−1 and assign x=i+j the integer cost

    H_i(j) = Σ_{l=1}^j (2C_il−1).

At site 3 assign −2xz. At site 1 subtract the minimum of their sum for the cell y,z. Consecutive differences as j increases are 2C_ij−1−2z. They are negative until the desired segment, then positive. Exactly the designated x survives with coefficient one. Negative exponents on individual factors are allowed. Any unused cell can be killed at site 1. Any unused local label at a middle site may map to zero.

Pack tiles into n² bins labeled by (a,c), each demanding n cells. A tile can be trimmed but all retained cells in it must use one bin. Within a full bin biject its cells with b. Sites 1 and 4 know the cell and emit ab and bc. The middle sites use their common tile to emit ac. Every target coefficient is one with no additional surviving tuple.

## Finite verification for 3≤n≤143

The checker specifies all partitions with integers only. Put p=⌊(m+1)/2⌋. For a count d and width w, start with d ones, enlarge the last ⌊(m−d)/(w−1)⌋ to width w and add the remainder to the preceding one when nonzero. Use the width-three list reversed for y. In rows of size one use width four for z, otherwise two. Six exceptions use explicitly listed multiplicities of widths 1,2,3. The checker verifies the sums, positivity, range and cut inequalities. No assertion that this simple default works outside the checked dimensions is used.

For reproducibility the certificate is a histogram computation. Start with n² bins of remaining capacity n. In descending tile area a, visit all positive capacities h≥a in increasing order, then all 0<h<a in decreasing order. At each capacity fill one bin at a time with up to max(1,⌊h/a⌋) tiles of this area, moving it to capacity max(0,h−ka) when k tiles were used. Quotas in the script use integer division to process many identical bins at once. A bin needing fewer than a cells discards the excess in its one last tile. A bin with a partial allotment stays available for subsequent smaller tiles. Tiles are never reused. Conservation of bins and exhaustion of all positive capacities are checked for every n. Thus the algorithm constructs the finite witnesses, with no appeal to an asymptotic trend. The 141 checked sizes account for 26,577,843 candidate tiles. E supplied a second set of partitions.

## The exceptional binary target

For m=3,n=2, let the rows of U be (0,8,8), (2,1,6), (4,6,4), and those of V be (3,4,4), (9,8,6), (4,4,3). Use costs 3U_yx+x and 3V_zx and subtract the cell minimum at site 1. Discard (0,0). The four bins, each with two cells, are

    {(0,1),(0,2)}, {(1,1),(1,2)}, {(1,0),(2,0)}, {(2,1),(2,2)}.

Their respective unique minimizing x values are 0,1,0,2. The two bins using 0 share neither a y nor a z. Thus the local coordinate rule still holds. This finishes sufficiency. The all-size statement relies on independently checked finite witnesses in addition to the asymptotic proof. It concerns exact unit coefficients in a limit. PI-11 concerns a different approximation question.
**Independent implementation.** The [second checker](../experiments/tiles_review.py) implements E11's eight override pairs and moving cuts at 7 and 13. It uses a bit mask to select the next fitting bin separately for each tile. Moving every bin of a given size in lockstep would implement a different procedure and can fail at 13. The two valid procedures need not assign the same labels to the same cells.
