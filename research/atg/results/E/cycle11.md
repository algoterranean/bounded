# E11 · Independent review of PI-12

**Signoff.** For every positive integer n the least m permitting a nonnegative degeneration A_m → B_n is ⌈n√n⌉. I checked the coordinator's row construction and the corrected [finite certificate](../../experiments/tiles.py). Necessity follows from [G8a](../G/cycle8.md), sufficiency above 143 from [E9a](cycle9.md), and larger source alphabets may discard unused letters. No normalized or native execution claim is involved.

## Local maps

Use zero-based groups. Let C_ij denote the first z position of group j in row i. For x=i+j, 0≤j<q, the difference of the proposed costs at j and j−1 is 2(C_ij−z)−1. This is strictly negative through the last cut at or below z, then strictly positive. Hence j_i(z), the group containing z, is the unique minimizer. Kill invalid j on the xy leg. The yz leg can subtract the minimum by a Laurent power and can discard any cell. Every surviving total exponent is nonnegative.

Site 2 recovers i from y and j from x−i. For fixed z, nonincreasing cut positions make j_i(z) nondecreasing in i. Thus x=i+j_i(z) strictly increases and site 3 can recover i and j from x,z. Each used rectangle has a single (a,c) value and the two yz sites know the cell's assigned b. No one needs an unavailable label. Extra cells in a partly used tile are killed only on a yz leg. The limit then contains each target tuple once.

## Independent finite checks

For n=1 take the identity. For n=2, the script's costs 3(u_yx+v_zx)+x have unique minimizers in rows y and columns z

    – 0 0
    0 1 1
    0 2 2

after killing (0,0). Pair the six cells in the last two columns by row, and pair the remaining two vertically. Each of (x,y) and (x,z) determines its pair. Assign the four (a,c) labels to these pairs and distinguish their cells by b.

I independently packed every n=3,…,143 using m=⌈n√n⌉, p=⌊(m+1)/2⌋, q=m+1−p. For k=p or q groups use t=⌊(m−k)/2⌋ triples, d=(m−k) mod 2 doubles and k−t−d singletons. My z grouping is constant across rows except at 7 and 13. The following overrides use counts of (singletons, doubles, triples).

| n | y | z |
|---|---|---|
| 4 | 0,4,0 | 2,3,0 |
| 5 | 3,0,3 | 2,5,0 |
| 6 | 1,7,0 | 3,3,2 |
| 8 | 1,11,0 | 1,11,0 |
| 10 | 0,16,0 | 4,11,2 |
| 11 | 3,14,2 | 9,2,8 |
| 14 | 1,26,0 | 6,16,5 |
| 20 | 0,45,0 | 2,44,0 |

For 7 and 13 order y groups by descending size. Use z lengths 1 followed by q−1 twos in nonsingleton rows. In singleton rows use seven ones and three fours for 7, or sixteen ones, a three and seven fours for 13. I also evaluated every candidate x in both cases, confirming the unique minimum and strict increase. Tile counts by area 1,2,3,4,6 were (35,1,4,24,36) and (192,1,23,107,253).

To replay the packing, start n² bins with n spaces each, then process tiles in descending area. Use the smallest positive residual fitting the whole tile, or the largest positive residual if no whole tile fits. Set the selected residual to its old value minus the tile area, clipped at zero. Stop upon filling all bins. All 141 sizes reached zero remaining space. The coordinator's six-exception variant batches repetitions in one bin using floor(room/size) when the tile fits. The residual is then below the current tile size and is eligible later for a partial tile. Each tile is charged once.

From the project root, `python3 -B atg/experiments/tiles.py | diff - atg/experiments/tiles.json` returned no differences with assertions enabled, covering 26,577,843 tiles. This finite computation certifies feasible assignments, with no claim of efficient preparation of the resulting channels or tensors.
