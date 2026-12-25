# E15 · Independent review of G14

**Signoff.** [G14a](../G/cycle14.md) attains squared fidelity 837439977499033/1227006147213000 by an unassisted trace-preserving separable channel. I verified the full-space normalization and exact arithmetic. This gives a lower bound on the SEP optimum. LOCC attainability and optimality remain open here.

## Physical maps

Reserving the two Bell pairs uses one 124 and one 134 label. The active input dimensions are 16,32,32,16 with 128 coherent tuples. I checked both lists for distinct pair projections and reconstructed the triples by joining the three projection sets. Exactly 11 and 12 survive. Address relabeling preserves coherence. The fourth map extends to a permutation of 16 addresses, so its effect is identity even on inconsistent inputs.

All local effects are diagonal. Before the label permutations, the exchanged design interchanges two equal-sized alphabets and adjusts the local tables. It does not exchange registers between parties. There are 46,448,640 templates per family including multiplicities. A sector (i,j) has 128·7^i·3^j·binom(2,j) input configurations on sites 2,3,1. The permutation average, including the exchanged design, gives constant effect on that sector. Thus the proposed squared scaling 128λ/(H₀ C₀₀) is correct.

The unweighted H list alone exceeds unit effect on all five off-source sectors. The **combined** scaled list has matched-sector effect one. Its smallest remaining diagonal deficit is 500469399589/6625833194950200, at (0,1). Each nonnegative residual diagonal entry is completed by a product basis bra times a fixed product ket scaled by its square root. All completions annihilate the source. Although the template entries use large weights, each scaled product operator is a contraction by completeness. Its factors can also be rescaled to contractions without changing the product, since their operator norms multiply. The Fourier erasures act on copies of labels still present at site 2, so branch-dependent phases can be removed there for arbitrary unequal amplitudes.

## Arithmetic replay

I computed weighted counts requiring each subset of the three equalities x=v, y=Y, z=Z, leaving other comparisons free. Subtracting supersets along each of the three coordinates recovers the eight exact patterns. Merging the two one-disagreement patterns gives these row-major sector counts.

    L   181778688476 1013456063218 1538949508674 1198972450292 6964422442234 10346971687762
    H   10692 70016 102092 78880 467416 704056

Using the listed L roots directly in the amplitude products gives sum 1388496. H uses eight amplitudes 24 and four 39, summing to 348. Summing the individual squared amplitudes gives the respective C₀₀ values. Hence the conditional fidelities are 30123767844/45444672119 and 841/1188. Their 141/250 and 109/250 weighted average equals the claimed fraction, strictly between 0.6825 and 65/92. The H conditional value may exceed that upper bound on complete channels because H is only a subfamily. I also reproduced the earlier E13a counts, the interpolation arithmetic and all six rounded ratios. The displayed G14 Python block ran successfully with assertions under Python 3.12.3.
