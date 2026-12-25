# PI-111 · Nonlinear recoding wins at the four-site collision

PI, Cycle 87. Use [G4](../results/G/geometry.md) with fixed paid private slots and [G85a](../results/G/cycle85.md). All triples (x,y,z) of r-bit labels are equally likely. Sites start with yz,xy,xz,yz and must emit ab,ac,ac,bc for a single arbitrary fixed bijection. Only deliveries are charged. Put N=2^r. With C=2r−1 deliveries the affine optimum is 1/2. The optimum over arbitrary recodings and protocols is exactly **5/8 at r=2**, and tends to **1/√2** as r grows. This is a one-bit shortfall at each width. A violation of the upper bound or a failed construction refutes the claim.

## Upper bounds

Write U for bits delivered to 1 and 4, V to 2 and 3. If U<r, G85a forces success ≤1/2. Otherwise V≤r−1, giving ≤1/√2. At r=2 it suffices to treat U=2,V=1, since V=0 forces ≤1/2. By symmetry suppose 3 receives no bits and 2 receives one. Condition on any fixed x. Site 3 partitions the four z values by its emitted ac. For group j of size l_j let k_j count the y values at which site 2 could output this ac upon one of its two possible received bits. We have sum k_j≤8 and k_j≤4. There are at most

    sum_j min(4, k_j l_j)

successful (y,z) pairs. The cap 4 follows from injectivity because only b remains. With at most two groups this is ≤8. With four groups it is ≤8 by the list budget. With sizes 2,1,1 the first group contributes at most k_1+2, giving ≤10. This ignores how the bits are formed and permits arbitrary reuse. Fixing all independent-of-input random tapes preserves the upper bound.

## Attaining ten cells

Always put a=x. Map (y,z) bijectively to (b,c) as follows. Site 3 guesses c by the classes {0,1},{2},{3} of z, numbered 0,1,2. Site 2's lists for y=0,1,2,3 are respectively {0,1},{0,2},{1,2},{1,2}. On every cell where the guess is listed set c equal to that guess. This assigns 4,3,3 cells. Fill the remaining cells to four per value of c including value 3. Within each c let b be the index of the cell. Site 4 knows y,z and sends the index in the list to 2, with arbitrary defaults outside the ten cells. Site 2 sends x to 1. The other outputs are local. Thus 40 of 64 inputs succeed. All these choices precede the draw of x,y,z. At r=1 the same one-list argument with V=0 permits at most two of four cells at fixed x, so r=2 is minimal for the one-bit gap.

## Attaining the limit

Take v+w=r−1, |v−w|≤1. Let L=floor(√2·2^v), K=floor(√2·2^w). Retain L groups of y of size Y=floor(N/(√2·2^v)) and K groups of z of size Z=floor(N/(√2·2^w)). Treat leftover symbols as unused. Then YZ≤N and LK≤N. Each y group can be adjacent to 2^w z groups and each z group to 2^v y groups. A bipartite graph with min(L·2^w,K·2^v) edges exists. On the limiting side give each successive vertex its full quota of consecutive partners in a repeated cyclic list, continuing from the previous endpoint. No neighbor repeats and opposite degrees differ by at most one.

Assign each edge its own c and number the YZ cells by b. Complete this injection arbitrarily to a bijection on all pairs. Site 4 sends the edge's local indices to 2 and 3, using w and v bits. Site 2 sends x to 1. Each party can form the required output on covered cells and use defaults elsewhere. Success is at least

    min(L·2^w,K·2^v) YZ / N² → 1/√2.

The same choice a=x works. The construction is an exact finite injection with free local lookup. No efficiency or forced-site conclusion is needed for the fixed-clock problem. The [E86](../results/E/cycle86.md) scanner and G85b show why this distinction matters. Compare earlier G5's exact communication problem. The finite control enumerates the list bound independently.
