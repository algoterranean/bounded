# PI-116 · Prefix reuse through bias amplification

Cycle 92, PI. External finite theorem for E and X review. Compare [R90b](../results/R/cycle90.md), [E91](../results/E/cycle91.md) and [Richelson and Roy, §2, shifted neighborhoods](https://www.cs.ucr.edu/~silas/papers/emltashma.pdf#page=6). The wide walk is due to Ta-Shma. The point here is preserving all unary prefix costs through amplification. This proof uses binary translations on **both** walks.

Fix rational η>0. For polynomially bounded b≥1 and H≥1 in a public n≥2, there is a deterministic multiset of b-bit strings of bias ≤1/(4H). At each 0≤j≤J=ceil(log₂ b), its first min(b,2^j) bits depend on a nested key with

    O(2^j H^(2+η) polylog n)

values. The last key indexes the list with multiplicities. Coarser keys are projections. Keys can be enumerated, truncated and individual bits evaluated in polylogarithmic sequential time per request after O((b+1)² polylog n) preparation. Only polylogarithmic data need be retained for these operations. Constants, including log powers, may depend on η and the fixed polynomial bounds. A failed parity, missing nested projection or excess stated cost would invalidate this construction.

## Initial coordinates

Let B be a power of two in [ceil(log₂(n+2)),2 ceil(log₂(n+2))) and λ=1/B. Take [R90b](../results/R/cycle90.md)'s list on b coordinates with parameter B. Round the number of inner rounds up to a power of two and initialize the rounded weights to that new count. The signed weight proof still works because the exponent in its lower bound only increases. Take field order R the first power of two ≥8·2^J B. With polynomial basis e_i use p₀=X, p_{i+1}=p_i²+p_i(e_i)p_i. The additive polynomial p_i kills exactly the first i basis directions by adjoining one coset at each step. Use f₁=1 and f_{2^{j−1}+h}=p_{J−j}^{2h−1} for 1≤h≤2^{j−1}, 1≤j≤J, retaining ranks through b. Degrees are distinct below 2^J. For field input z and inner-list index i use bit ⟨c_i,f_k(z)⟩ at rank k. A nonempty sum of these polynomials has at most 2^J−1 roots. Inner bias ≤1/(8B) gives base bias ≤λ. Trial division and sorted Walsh stages cost O((b+1)² polylog n) including ceilings and rewinds as in E91. The inner list has polylogarithmic length and can be scanned for each lookup.

Thus the base index a=(z,i) is uniform on a binary cube of dimension l=O(log n). Its level-j projection retains i and deletes the first J−j field coordinates, using O(2^j polylog n) keys. Projection is linear in the index. The sample as a function of that index need not be linear.

## A wide walk

Fix integer s>2 with 2s/(s−2)<2+η. Use the elementary [field list](seeds86.md) of bias ≤λ² on l bits as outer translation table v indexed by h bits. Take the least binary field size greater than l B² and enumerate all pairs, so 2^h is polylogarithmic. Similarly make a list of bias ≤λ on sh bits for the inner translations, with size D=O((shB)²) a power of two. Both tables may be scanned in polylogarithmic time as s is fixed. The inner state y consists of s blocks of h bits.

Start with independent uniform a,y. Each block of the walk visits slots 1 through s. At slot j record the base sample at a, replace a by a+v(y_j), and add an independent inner translation to y. Return the bitwise XOR of all recorded samples. The full index is the initial a,y and all inner choices, including the final one. Only the initial a needs projection. Every displacement of a is independent of that initial value, so truncation preserves all required prefixes. Compute each requested bit by replaying this short walk with a zero-padded representative of the retained initial bits.

## Operator estimate

Fix a nonempty parity. Write F for multiplication by its base sign, so |mean sign|≤λ, and M for the average outer translation, Π for projection to constants on the outer cube. Walsh characters give ‖M−Π‖≤λ². Use normalized Euclidean spaces. On the two cubes let U_j multiply by the present sign and substitute a+v(y_j) for a in its argument. This is an isometry. The inner average is P+E where P averages the inner index and ‖E‖≤λ. The kernel E is convolution by a signed measure of mass zero.

Consider the product U₁(P+E)…U_s(P+E) in that order. In its expansion an occurrence of

    P U_i E U_{i+1} … E U_k P          (i<k)

is zero. Indeed fix all intermediate inner increments. Starting with uniform y, the slots used are distinct, and their values after the specified shifts are still independent uniform blocks. The right projection discards the final y. The outer operator is therefore (FM)^{k−i+1} regardless of the increments. Summing with even one signed increment of mass zero gives zero. Consequently the P's in a surviving term form a single consecutive run, or are absent.

A run of r≥1 projections compresses its r−1 intervening slots to (FM)^{r−1}. For m≥1,

    ‖(FM)^m‖ ≤ 2^m λ^{m−1}.

Expand each M as Π+(M−Π). With a occurrences of the error there are at least max(0,m−2a−1) adjacent pairs of Π's. Each such adjacency pays |mean sign| by ΠFΠ=(mean sign)Π. The errors pay λ^{2a}. For m=0 use norm one. Hence the whole block has norm ≤4^s λ^{s−2}, including terms with zero or one projection. No independence across blocks was assumed.

## Enumeration budget

For large B set p=(s−2)log₂ B−2s>0 and use t=ceil(ceil(log₂(4H))/p) blocks. The expectation of the parity is bounded by the t-th power of the block norm, using constants at both endpoints. This gives the claimed bias. Since h=O(log log n),

    log₂ D ≤ 2 log₂ B + O_s(log log B + 1),
    D^{st} ≤ H^{2+η} polylog n

for all sufficiently large n, by the strict choice of s. The initial inner state contributes 2^{sh}=polylog n. If p≤0 use the elementary field list instead, enlarging constants for finitely many n. Integer comparisons suffice to choose all sizes. Index lengths are O(log n), the walk length is O(log n), and even regenerating every displacement per request costs only polylogarithmic time. The [controls](../experiments/walk92.py) test the projection and cancellation separately.

The list bound concerns prefixes in one order. A useful order must still be computed and charged. No inference about an arbitrary proof generator has been made.
