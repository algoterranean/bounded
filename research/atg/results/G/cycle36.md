# G36 · Nonlinear drafts on changing pairs

G, revision 1. Proposed proofs for PI and A or X review. External circuit claims, v1 throughout. Dependencies [G32a,b](cycle32.md) and the explicitly identified results below. Neither P ≠ NP nor an internal arithmetic argument is assumed.

## G36a · Collision bound for adaptive covers

Fix 0≤ρ<1/2, 0<κ≤1 with H₂(ρ)<κ, where H₂ is binary entropy in bits. Fix a polynomial record bound mᵃ. For every sufficiently large C, every fixed B≥C and all large raw table lengths m use r=poly(m) pairs with r/log m tending to infinity. Take any family of valid tables E of that size. For each x in {0,1}ʳ use the ordinary G32 formula or the routed formula below, with pair i enforcing XOR xᵢ on its two names. The disjoint ordered pairs of names may change with E,x. Both the routing and all record descriptions must have polynomial-size shallow circuits, of class AC⁰ or AC⁰[2] as specified.

Each record gives an ordered list S of s distinct pair numbers and a draft parity p on each, with C log m≤s≤B log m. Sizes are fixed per record at a given m. The list and predictions can depend on the entire E,x. Its residual z has components xᵢ XOR pᵢ for i in S in the returned order. Require for every E and every record

    Pr[z(X)=z(X′)] ≤ 2^(−κs)

for independent uniform r-bit X,X′. In particular this holds if all fibers have size ≤2^(r−κs). No independence between records is assumed.

On every native success by T=(n+2)² inclusive, require that there exist a 2r-bit draft d and nonnegative real weights wⱼ on the records with the following properties.

* Every pair i has total incident weight one.
* A record of positive weight predicts the parities of d at all its listed pairs.
* Some satisfying assignment differs from d in at most ρr positions.

Then **one nonuniform shallow proposal in the same class gives a verified failure on every E in the family**. This includes arbitrary switching among partitions, and compatible overlapping fractional covers chosen after the computation. The uniform AC⁰[2] version holds with uniform layout and record circuits and bounded algebraic degree over the binary field for the residual bits as functions of x at each E. Negation would give qualifying families and arbitrarily large lengths defeating every proposal of the indicated type.

### Formula, distance and construction

For each ordered pair of names a,b from a permutation of 1,…,2r put u=a if xᵢ=1 and u=−a otherwise. Use (u∨b),(¬u∨¬b) and append tautologies on c=2r+1−a and d′=2r+1−b, each as the positive and negative literal together. The four clauses take

    2(6+a+b)+(6+2c)+(6+2d′)=8r+28

tokens. Hence n=24r²+84r regardless of the routing. Enumerating the ordered names and bit value for each slot gives fixed output offsets and polynomial-size AC⁰ routing. The supplied answer puts zero on a and xᵢ on b. Padding by the fixed tautologies of G32 is also allowed. There are exactly 2ʳ solutions. For a complete draft the minimum Hamming distance to the entire solution set is the number of wrong pair parities, since one flip repairs each bad pair independently. This metric is unchanged by relabeling names with the matching assignment permutation or by flipping both draft bits of any pairs.

Choose rational η with ρ<η<1/2 and H₂(η)<κ. For one record let p(z) denote its probability mass function on uniform X. Its squared norm is the collision probability. The ball of weight ≤ηs has size at most 2^(s H₂(η)) since each such word has probability at least 2^(−s H₂(η)) under independent Bernoulli η bits. Cauchy–Schwarz gives

    Pr[wt(z)≤ηs] ≤ 2^(−s(κ−H₂(η))/2).

Choose C so the sum over all records is below 1/4. Among m+1 independent samples the chance some E misses all good samples is at most 2^m 4^(−m−1). Thus a common sample list can be hardwired. Evaluate every record in parallel, count the O(log m) residual bits by truth tables and select the first sample with all weights above ρs (use a fixed rational threshold strictly between ρ and η). For any compatible cover, summing the weighted residual counts gives precisely the number of wrong pairs of its draft. This exceeds ρ∑wⱼsⱼ=ρr, excluding every success. Emitting the good pair thus gives W₂. No cover search enters the circuit.

For uniform AC⁰[2] take D≥1 a fixed degree bound. Use [Viola, Theorem 2, p. 3](https://www.cs.columbia.edu/~viola/papers/d.pdf#page=3) to XOR D independent small-bias samples into one generator fooling each degree-D sign to error at most m^(−a−B−3). The theorem gives error 16 ε^(1/2^(D−1)), so inverse polynomial input bias suffices. Each nonempty XOR of residual coordinates has degree at most D. Expanding a point indicator as a product of half-sign sums gives point error at most the displayed generator error. There are ≤mᴮ points per record. Thus the bad probability remains below 1/2 over the sample space. Enumerate all seeds as in [G32](cycle32.md), using [Healy and Viola, Theorem 4(2)](https://www.ccs.neu.edu/home/viola/papers/FieldOps.pdf#page=6) for field powers with exponent length O(log m). For uniform testing use the constant margin between two rational thresholds inside (ρ,η) and the padding of G32 via [Kopparty and Srinivasan, Theorem 2.4](https://theoryofcomputing.org/articles/v014a012/v014a012.pdf#page=6). Uniformity here requires the public parameters and routing offsets available as in G32.

**Concrete certificate.** If, given the outside r−s bits and b auxiliary bits, a residual permits unique recovery of the other s input bits, every fiber has size ≤2^(r−s+b). In a fixed ordered block this holds for predictors using any earlier bits, exterior bits and b shared feedback bits, by sequential XOR recovery. Nonlinear examples include products of earlier bits and an arbitrary shared exterior word. One may even choose the next still unused index adaptively from the recovered earlier bits, provided the block and the rule are known. With b=0 the threshold is 1/2. No bound on cumulative reads follows.

## G36b · The entropy boundary is sharp

For every 0<ρ≤1/2 with H₂(ρ)≥κ, the collision hypothesis alone cannot force avoidance, even on a fixed disjoint block partition and with nonuniform AC⁰ records. To falsify this obstruction one would need the promised coverage or the collision bound to fail on the following construction.

Take equal blocks of s=Θ(log m) pairs and r a multiple of s, say s⌊√m/s⌋. Put t=⌊ρs⌋ and V the volume of a binary ball of radius t. Then V≥2^(s H₂(ρ))/poly(s). Indeed the t-th mass under binomial parameter t/s is maximal and at least 1/(s+1), and rounding changes the exponent by O(1) for fixed positive ρ. A code of at most ⌈(s+1)2^s/V⌉ centers covers the cube, by choosing this many independent uniform centers and bounding the expected number missed by 2^s exp(−s−1)<1. Split the centers into groups of size at most ⌊2^((1−κ)s)⌋. Only polynomially many groups in s are needed even at equality.

Give one record per group per block. It predicts the nearest center of that group with deterministic ties. Every residual value has at most the group size in preimages on the block, since a center together with the residual fixes the bits. Thus the collision bound holds. For every x one can select one group per block to achieve total distance at most ρr. The records are truth tables on s bits, so polynomial in m. Their number is ≤m for large m in this example. On the ordinary G32 encoding the padded 37-state scanner succeeds on every x in ≤n+2 steps. For any smaller rate satisfying G36a, the scanner's full success excludes simultaneous satisfaction of both promises. Its own exact predictions have collision probability one.

Above the strict entropy threshold H₂(ρ)>κ the obstruction even permits bounded degree. Choose one sufficiently large **constant** tile size l so the whole covering code fits 2^((1−κ)l) centers. Take blocks of lengths divisible by l and repeat this same nearest-center map on successive tiles. The multiplicity bounds multiply and each output has degree at most l. This does not claim bounded-degree sharpness at equality.

## Independent review of A32

**A32a passes.** At fixed E, even after conditioning on the entire exterior of a color class, no prediction in that class uses a class bit. Thus the entire class of residuals is jointly fair. The low-weight estimate follows by Markov on z^W for 0<z<1. The ignored small classes remove fewer than (2d+1)τs positions, leaving enough to force a low-weight large class. The upper bound of (d+1)s on all relevant inputs suffices for the small-bias transfer. A gap test must accept every weight above ηs and reject every weight ≤ρs. The complement example covers exactly at the endpoint. The signs and padding match G32b. The argument does not require the chosen records to be determined before x.

**A32b passes with the corrected [R32](../R/cycle32.md) device.** Eliminating B_g locally consumes at most h blocks containing pivots. Setting every remaining bit outside the k retained blocks and the pivots to zero, then solving pivot equations, forces BA=0. On this subspace the predicted maps are affine and the machine tests all masks supported on the retained blocks. Extra storage is bounded by the whole-word expression in [A32](../A/cycle32.md). The dense term is O(J w 2^(w−d)) bits plus polynomial in w, within the high-word reserve for large fixed d. The number of trials gains 2^h, bounded by n^(1/4) in PI-31 mode and O(n^(1/8)) in dense mode. With the [R12a](../R/cycle12.md) framing cost the larger bound is O(n^(13/8) polylog n), strictly below its required growth. The subspace experiment requires the explicit sketch.

## Cost and review record

For G36a the proposal pays (m+1)r advice bits for the sample in the nonuniform version, in addition to the stipulated public circuits. The uniform version enumerates polynomially many seeds of O(log m) bits with no advice. The pair length is 2n+1+2r. All record tests, routing cases and first-passing selection take polynomial size and constant depth. Program preprocessing, caching and answer selection are unrestricted subject to the hypotheses and the original native deadline. No runtime lower bound, internal correctness certificate, independence or unrestricted selector consequence is asserted.

Run `python3 -B results/G/cycle36.py` from atg. Expected `G36 finite controls 1552 14 768 512` for minimum distances over all permutations through two pairs, the original scanner through three pairs, Cauchy tests on all two-bit functions and a split seven-bit covering code. Check the collision quantifier after routing, the weighted equality, the polynomial seed count and the distinction between the two layouts. Next test whether low collision loss follows directly from the directed dependence of actual execution records, without assuming a feedback budget.
