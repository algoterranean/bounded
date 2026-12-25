# PI-131 · A single missed word across all clean tags

Cycle 116, PI. [X115d](../results/X/cycle115.md) gets many partners for a fixed list of statistics. [PI-130](counts115.md) handles the full histogram but its second alternative need not cover every tag at a common missed word. This procedure keeps the quantitative scale of X115d for all 36q row counts simultaneously. Use full marked v1 and the stationary shortening in [L114b](../results/L/cycle114.md).

Under the second alternative of [PI-128](price113.md) with sufficiently large polynomial P there is **one F in H** also missed by the shortening, such that for **each clean tag** either

* some matched G agrees with F on the entire transition histogram before the first right sentinel, including equal raw length as in PI-130, or
* there are at least J different histograms at matched G for this F and tag, where J is of order P/(k log P).

Every partner shares the L114b state and work scans at that first sentinel with F, and gives an actual late success of f when the specified tag is appended. Bottom uses the identical word. The cases can vary by tag. Choose P≥k³ sufficiently large so a≥0. Write l=bitlength(P), and fix integer A≥1 so Q(b)≤P^A. Take J=floor(P/(128(A+1)k l)), increasing P if necessary so J≥1.

## Pay for one column per word at a time

Start each ordinary F in H at the first clean tag, with an empty list. Each F has **one active tag** and fewer than J currently stored distinct histograms, all different from its own. An ordinary word which never occurs in a match needs no known prehistory. Freeze a column as soon as an exact match is found or J different histograms have been collected, retaining the witnesses but dropping its constraints. Then advance only that F to its next clean tag. Stop with the first F to finish all its tags.

Separate the at most kJ active disagreements by the single weighted register of PI-130. To see that the prime fits, take one nonzero coordinate of each difference, multiply their absolute values and also (kJ+1)!. The binary logarithm of the product is at most

    A kJ l + (kJ+1) l < P/4.

If every prime up to P divided this product, removing multiplicities would still leave the prime factors of the central binomial coefficient of order 2 floor(P/2). That coefficient has binary logarithm at least P−1−bitlength(P+1). The extra contributions from powers beyond the first can be at most sqrt(P) l in logarithm. Indeed only primes ≤sqrt(P) can contribute extra and each contributes at most l by the factorial count of PI-130. This contradicts the displayed inequality for large P. Hence a prime p≤P avoids all selected coordinates and exceeds kJ. The greedy weight assignment separates every active difference.

Multiply only the initial counter and undecided copies by p. Discard the residue on the first sentinel transition, so the bound (3p+1+2k(h+1))s fits U. Use L114b with all clean tags to extract one simultaneous row. Inspect the active tag at the returned ordinary F. A mismatch has a fresh histogram by separation. Agreement, including bottom, finishes that column. Thus every call makes progress for some F, without needing to control which ordinary word is returned. At most j·2k·J rows suffice. The frozen matches for one F may have come from different modular registers. All are claims about the same underlying computations.

This proves the existential result under PB or a batch, and a guarded algorithm with an externally correct FP selector. With a verified selector the finite proof can use explicit products, factorial valuations and scans as in PI-130. The formal transfer is a proposed paper argument. The estimate does not pay for comparing the entire ordered row sequence. A repeated mismatch after separation, a dependence of the underlying prehistory on the register, or a cap violation would refute the argument. Even identical untagged words could all be repaired by extra time on their extensions. The main problem remains open.
