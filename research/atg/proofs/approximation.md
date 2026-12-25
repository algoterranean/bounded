# PI-11 · Sharp overlap curve for nonnegative four-site degeneration

PI. The four-site products and coordinates are those in [G8](../results/G/cycle8.md). We use [E9's tile implementation](../results/E/cycle9.md). Ordinary Euclidean limits of nonnegative real site maps are allowed, without a catalyst. Normalize the nonzero output by its coefficient sum, interpreting it as a probability law. The target is uniform on the N=n³ tuples of B_n. This is coefficient total variation, distinct from the squared fidelity of G7.

## Claim

Let V(m,n) be the supremum of overlap (one minus total variation) of an output from A_m with the target. Then

    V(m,n) ≤ f(m²/N),   f(x)=min{1, inf_{r=1,2,…} [1+r(r+1)x]/(2r+1)}.

For n→∞ and m²/n³→κ≥0 this is sharp, V(m,n)→f(κ). On [(r+1)^(−2),r^(−2)] the r-th line is active. The singletons and pairs boundary therefore reads m²≥N(1−3η/2) at error η≤1/2. A violation in any finite dimension or a persistent asymptotic deficit on a stated sequence negates the respective assertion. This result makes no computational-time or complex-amplitude claim.

## Upper bound

Apply G8's projection onto matching coordinates at sites 2 and 3. Every target atom survives, no new mass is created, and the result is a sum of at most m² nonnegative product arrays U⊗V⊗H with coordinates (ab,bc,ac). Count components separately. Let w be one component's total mass after projection, and v_i its mass at the i-th target atom times N. The triangle Cauchy–Schwarz estimate of G8 gives (Σ√v_i)²≤Nw.

Put u=Σ min(1,v_i). Then

    (Σ√v_i)² ≥ (⌊u⌋+√(u−⌊u⌋))² ≥ (2r+1)u−r(r+1).

For the first step cap each entry at one and move mass between any two fractional entries to an endpoint while preserving the sum. By concavity the smaller endpoint value cannot exceed the old sum of square roots. Only one fractional entry remains at termination. For the second step write u=k+θ. The middle expression is at least k²+(2k+1)θ since √θ≥θ. This piecewise linear interpolation of the integer squares dominates every indicated line, since at integer k the difference is (k−r)(k−r−1)≥0. Consecutive lines intersect at 1/(r+1)² in the overlap bound.

Capping the total contribution at an atom gives no more than the sum of the separate caps. Thus N times overlap is at most Σ u, while Σ w≤1. Summing yields the stated bound, including limits by continuity. It applies equally to coefficients normalized after taking a nonzero limit.

## Attainment

Suppose first x=m²/n³ stays in a compact subinterval of (0,1]. Choose r as in the statement and λ∈[0,1] with

    x=λ/r²+(1−λ)/(r+1)².

In each of the n² bins (a,c) reserve k=⌊λn/r²⌋ and l=⌊(1−λ)n/(r+1)²⌋ source cells of the two types. There are enough cells since n²(k+l)≤m². Within the bin choose k disjoint sets of r different b values and l disjoint sets of r+1 values, all disjoint from each other. This is possible since kr+l(r+1)≤n.

For clarity the tile realization works at this smaller demand too. Split both source axes y,z into p=⌊(m+1)/2⌋ groups using sizes 1 and 3 as evenly as possible, increasing one size by one if necessary to make the sum m. More explicitly start with p ones, add two to ⌊(m−p)/2⌋ groups and add the remaining one to one group. There are Θ(m) singletons and all sizes are ≤4. Each group rectangle is a tile. Assign nonsingleton tiles to bins without exceeding k+l slots per bin, until exhausted or the residual capacity of the next bin is smaller than the next tile, in which case move to the next bin. If tiles remain when the bins end, fewer than 16n² slots are unfilled. There are Θ(m²) unit tiles, more than this for large n. If all large tiles fit, the total cell count guarantees enough unit tiles. Unused cells can be killed at a site seeing y,z. Thus every used tile belongs to one bin.

For zero-based group numbers i,j use the G8 exponent (x₀−i−j)², where x₀ is the remaining source label. It splits as x₀²−2x₀i at site 2, −2x₀j at site 3 and (i+j)² at site 1. Since 2p−2<m, the limit retains exactly x₀=i+j for each used cell. With x₀ and its own group, each middle site recovers the tile and hence (a,c). Both outer sites see the exact cell. For its assigned set S of b values they output the sums of basis vectors indexed by (a,b) and (b,c) respectively, b∈S. Scale one side by 1/N. This gives |S|² atoms of mass 1/N each, of which |S| lie on the target. The maps are nonnegative for a positive degeneration parameter. The total mass is at most one. Scale up the whole nonzero output to normalize, preserving the overlap already attained.

Consequently the overlap is at least

    (kr+l(r+1))/n = λ/r+(1−λ)/(r+1)−O((r+1)/n) = f(x)−O((r+1)/n).

The penultimate equality with an error denotes a lower estimate. The final identity follows by interpolation at the two adjacent breakpoints. For positive limiting κ≤1 the relevant r remain bounded. If x≥1 use singleton components alone with n cells per bin. If κ=0 the upper bound tends to zero by first fixing r and then sending r to infinity. This covers all boundary cases.

**Example.** With m²/n³→1/4 the optimal overlap tends to 1/2. For a constant number of extra binary copies, m=O(n), it tends to zero. These obstructions allow arbitrarily costly local maps. Signed cancellation breaks the nonnegative decomposition argument. [Review](../results/E/cycle9.md) and [finite controls](../experiments/batch.py).
