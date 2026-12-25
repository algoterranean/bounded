# PI-130 · Matching the transition counts before the first sentinel

Cycle 115, PI. Fix any polynomial demand J≥1 in the original marked length plus unary k, with nonnegative integer coefficients. Use [PI-128](price113.md) with fixed r and a sufficiently large fixed power P of |e|+k+2 times a fixed constant. It can simultaneously satisfy [PI-129](density114.md). Take L=0 in [L114b](../results/L/cycle114.md), and use **all** clean tags. The following disjunction holds in the no-batch alternative of PI-128.

1. There is one missed word F in H, also missed by the stationary compression of f. For each clean tag i there is a nonempty positive Gᵢ through b with that same first-sentinel profile as F, on which adding i gives a late success of f as in PI-128. In the compressed untagged computations up to but excluding that scan, **every transition row is used equally often** on F and Gᵢ. At the bottom profile, where the sentinel is never scanned through Q(|F|), one can take Gᵢ=F.
2. For at least one clean tag, there are J distinct pre-sentinel transition histograms on nonempty preimages through b whose tagged extensions are such late successes.

At bottom the common untagged computation means using the same word through the untagged deadline, freezing a halt. Record only live transitions. At other profiles histogram equality gives identical elapsed time, emissions counted separately by symbol, and use counts by state, input symbol and pair of work trits. It also gives **equal input lengths**. Right movement minus left movement, discarding attempted left moves at the left sentinel, gives the actual displacement to the first right sentinel. This equals length plus one. No inference that ordered outputs, work tape contents, positions on hidden-wall tapes or underlying words are identical is made.

## One modular register

Let q be the state count of the stationary compression and number its 36q live scan rows. They include the state. Store a residue starting at zero. Add an arbitrary fixed weight of the executed row modulo p in the same transition until the first right sentinel. Condition the [L114b](../results/L/cycle114.md) switch on that residue in addition to both scanned trits and the control state. The sentinel itself contributes no weight. Use a common bottom bin for no such scan by the untagged deadline. The counter does not influence actions before this scan, so all underlying histograms are independent of the weights. The cap is at most

    (4+2k(h+1)) p s.

The resulting table admits at least one match under all tags by L114b, since D≥1, provided the cap fits U. Concretely, select an empty recorded bin per profile as long as every profile has one. Apply the PI-128 challenger to that table. A verified error either gives the original batch by its guards or fills a previously empty bin. A bottom error fills its whole profile. Once one profile has no empty bin, its ordinary word comes from H and the tag columns give the required late successes. This takes at most the number of bins in calls plus one. Equal residues hold at every nonbottom match.

## Separating earlier mismatches

If all histograms in this match agree with the ordinary one, finish. Otherwise store one pair consisting of an ordinary histogram and a different histogram for its tag. Keep witnesses for the tagged histograms. Stop if any tag reaches J distinct histograms. Before this occurs there can be at most K=2k²J stored pairs, counting tag labels. Ensure the next match cannot repeat a stored disagreement.

For every difference vector select one nonzero coordinate. Multiply the absolute values of those selected coordinates and (K+1)!, calling the product T₀. Its bit length is at most

    R = 2 + K bitlength(Q(b)) + (K+2) bitlength(K+2).

There is a prime p≤16(R+2)² not dividing T₀. Indeed with n=16(R+2)², the central binomial coefficient is at least 2^n/(n+1), and the exponent of any prime in it is ≤floor(log_p n), by the factorial floor sums. It therefore divides the least common multiple of 1 through n. If every prime up to n divided T₀, this least common multiple would be ≤T₀^bitlength(n), impossible since n−bitlength(n)>R bitlength(n). Trial division suffices. Thus p>K and no stored difference vanishes as a vector modulo p.

Assign row weights in order. For each difference, at its last nonzero coordinate modulo p, forbid the one residue making the dot product zero. There are at most K forbidden values at any step. This separates all old pairs with a single register. Each new disagreement is therefore fresh, and at most K+1 matches suffice.

## Uniformity and limits

The polynomial b in PI-128 depends on P, with degree fixed before choosing its scale. Hence R grows only logarithmically in P at fixed k,J. The ratio U/s is at least 16(P+h+4), so one sufficiently large fixed power and constant for P covers every cap above and ensures a≥0. This choice is polynomial in the original data for the fixed demand. All weighting, matching and challenger work is polynomial, including the full marked tables. An FP selector gives this construction or an original batch. With a T-verified selector one can verify the guarded construction by length induction on the stored records, the modular sums and the explicit factorial products and division counts, then [PI-89](induction65.md) conservation. In particular the prime estimate uses only products with polynomial bit widths and elementary inequalities. For n as above, bitlength(n)≤4(R+2) by the binary length estimate on R+2. No unbounded prime-density theorem is required.

This uses order-independent counts of the actual executed rows. Two distinct orders can have the same multiplicities. The second alternative can hold at many different lengths or many times at one length. Also, increasing J changes the optimizing table. This does not force one fixed table to realize unbounded diversity. An unmatched scan, a state cost outside the displayed cap, or a repeated stored disagreement would refute the corresponding argument. No claim of intrinsic SAT hardness or of PB ⇒ Many follows.
