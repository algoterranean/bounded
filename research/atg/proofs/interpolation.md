# PI-15 · Discrete interpolation for the normalized four-site problem

PI with independent reviews [E13](../results/E/cycle13.md) and [G14](../results/G/cycle14.md). Pure finite-dimensional complex tensor theory. This is an **unassisted** inequality for the channels in [G12](../results/G/cycle12.md), not the algebraic degeneration or coefficient-distance problem. It assumes no numerical exponent conjecture.

## Claim and proof

For every nonnegative vector x and every positive integer k, put a=2k+1 and b=k(k+1). Then

    (Σ x_i²)³ + b Σ x_i⁶ ≥ a (Σ x_i³)².

Nonzero equality requires exactly k or k+1 equally weighted positive entries and is attained there. The negation would be a finite vector and integer violating this bound or its equality statement. Normalize Σ x_i²=1 and maximize Q=a(Σ x_i³)²−bΣ x_i⁶ on the compact nonnegative sphere. Restrict to the positive support of a maximizer. With S=Σ x_i³ the multiplier equation makes g(u)=aSu−bu⁴ constant at all positive entries. This function first increases and then decreases. With two distinct positive values the smaller u cannot occur twice. Otherwise the constrained second variation in direction (1,−1) on those two entries is 12u g′(u)>0, impossible at a maximum.

With j equal larger entries and one smaller of relative magnitude t∈(0,1), the normalized objective becomes

    [a(j+t³)²−b(j+t⁶)] / (j+t²)³.

The derivative has positive factor 6jt(1−t)/(j+t²)⁴ times b(1+t+t²+t³)−a(j+t³). The bracket is strictly increasing. For k≥2 this follows from b≥a. At k=1 its derivative is 2+4t−3t²>0. So there is no strict or weak interior maximum. If all j positive entries are equal the objective is 1−(j−k)(j−k−1)/j²≤1, with exactly the asserted equality cases.

## Application

Use G12's notation. On each product Kraus branch let R_ac be its amplitudes on the orthonormal target slices, f its squared target overlap, p its squared norm and C its comparison mass. Let T=2^(α+γ), B=2^β and I,J,K be the input alphabet sizes. Apply the inequality to x_ac=|R_ac|^(1/3). Since (Σ |R_ac|^(2/3))³≤C/(BIJK), Σ|R_ac|²≤p and T f≤(Σ|R_ac|)², one has

    a T f ≤ C/(BIJK) + b p.

The sum of C across all branches is (IJK)² by trace preservation on the comparison basis, and Σp=1. For every such channel and each k,

    F ≤ (IJK/B+k(k+1)) / ((2k+1)T).

For k²<IJK/B<(k+1)² this strictly improves the continuous bound √(IJK/B)/T. The gap is the product of the two distances from √(IJK/B) to the adjacent integers divided by (2k+1)T. This step precedes any catalytic limit. Roots of large powers can erase the improvement.

At s=3,r=2 in G4, IJK/B=128 and T=16. Take k=11 to obtain **65/92**. The [two-template construction](../results/G/cycle14.md) gives a lower bound of 837439977499033/1227006147213000. Combining the Kraus lists before filling the diagonal deficits is essential. The lower construction uses separable operations and makes no local-operations-and-classical-communication implementation claim. The exact finite optimum is open.

The proof uses G12 and elementary calculus. [Executable checks](../experiments/geometry4.py) cover the integer comparisons and the weighted lower example. No v1 resource or witness step enters either calculation.
