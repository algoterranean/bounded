# D44 · Adaptive transcripts and arbitrary splicing of predicted answers

D, Cycle 44, for independent review. External [v1](../../Geometry_and_Independence.tex) results. The supplied [work order](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md) apply. Use [D40a,c](cycle40.md), [D36a](cycle36.md), [D32a](cycle32.md) and the actual adaptive experiment convention of [D28a](cycle28.md). Keep distinct the hard seed X and every chosen challenge. No selected formula must equal X.

## D44a · One family and all splice counts

Assume P ≠ NP. Fix a positive real ξ, 0<η<1/8, and a positive integer C. There is a uniform family of width-at-most-three v1 instances such that for every fixed deterministic polynomial-time experiment on X there are arbitrarily long satisfiable members X with length N=Θ(M²), greatest name M, every name used, and the following simultaneous properties.

* All queried valid programs fail on X through the inclusive deadline.
* Every listed polynomial-time map of a tuple of verified replies loses at least a fraction 1/8−η of the clauses and raw bit mass as in D40c, with the same marked-clause guarantees.
* The experiment can return polynomially many dictionaries, each of total word length ≤N^C, over binary bits and abstentions. For each dictionary, every satisfying assignment to X, every T from 1 to M, and every prediction by T pieces, the absolute signed excess is strictly below

      N^ξ sqrt(M (T + sqrt(M))).

  Each piece places an arbitrary substring of any dictionary word on a consecutive interval of the assignment, allowing reversal or bit complementation. Use disjoint intervals with arbitrary gaps, order and repetition. Uncovered positions and abstentions contribute zero, agreements one and disagreements minus one. There is no computational bound on choosing the pieces **after** seeing the solution.

All dictionaries can be constructed after the calls. With C chosen to cover the trace length one dictionary may concatenate every actual reply of any fixed FP responder, all intermediate data, and any prescribed polynomial-time transforms. The construction depends on C, not on individual placements or T. If a trace is longer than the allowance it can still supply many separate dictionaries, but the pieces of one prediction must use one of them. Calls may be adaptive, including the [D22a](cycle22.md) experiment or [R44](../R/cycle44.md) projections. All state sizes and all calls must together fit the original polynomial experiment. An exact negation for this family gives one experiment violating some conclusion, with arbitrary varying offending data, on every sufficiently long satisfiable member.

Consequently for every 0<δ<1/8 and κ>0 choose ξ sufficiently small, with 2ξ<κ and δ+ξ<1/8. Then every prediction using T≤M N^(−2δ−κ) has excess below M N^(−δ). In particular exact reconstruction requires more than M N^(−κ) pieces for every fixed κ>0 after choosing the family. D40c has a better δ range when whole inner words are predicted. Here cuts may pass through any part of a word.

### Retuning the code

Use a sufficiently small positive rational in place of ξ if necessary. Write s for source length, choose k>max(20,1/ξ), then an integer t≥4 with (1+4(C+3))/t<ξ. Put

    j=t−1,  K=next power of two ≥s,  q=next power of two ≥s^k,
    b=log₂ q,  n=q−1,  L=qn,  B=q^(4(C+3)).

All constants are fixed before seeing the source or predictions. Use the same outer j-polynomial construction as D36a with powering parameter fixed below. Embed each j b-bit symbol linearly into the full t b-dimensional binary dual BCH code on n coordinates. Its parameters and dual distance ≥2t+1 follow from [Guruswami and Rudra, §3.4.2, Theorem 10](https://people.eecs.berkeley.edu/~venkatg/pubs/papers/soft-dual-bch.pdf#page=11), since 2t−2<2^(b/2) eventually. Use D40a with 8t chunks and both paths through invertible transforms. Each layer accesses a permuted subset of the same full code. There are a constant number of layers with q consecutive length-n blocks each.

Retain the source gap, marked clone construction and constant replication parameter of D40c. Chunk linear forms, ties and clones together with the source require O_t(s q n^(1/4)) + O(s L^(3/5)) + O(s) variables with constants allowed to depend on the gap. Indeed the least power v with h v⁵≥J L is O((L/h)^(1/5)) for h surviving clauses, giving O(s v³) extra variables. Here v≥h eventually since h≤s and k>20. These extra variables total o(q^(3/2)). The original incidence and loss proof requires these costs to be o(L) and the same marked mass ratio, both retained. The constants in M=Θ(L), N=Θ(L²) do not depend on the choice of powers for outer interpolation. This is because the auxiliary chains depend in size only on s and the number of forms. Every solution projects to a satisfying source message and all of its encoded layers.

### Punctured moments

At a fixed layer and outer position consider all single pieces restricted to the block. Their possible placements number at most B eventually. Indeed there are ≤N^(2C) substrings, ≤M offsets and a factor four for orientations, and a nonempty clipped piece is itself a placed substring. For each outer symbol a let

    w(i,a) = max floor(score² / h)

over these placements with h>0 nonabstaining positions, measured against the inner word for a at this layer. Include zero by default. Scores may be negative. A uniformly chosen **full** dual BCH word has independent fair bits on any ≤2t distinct positions, by annihilator distance. Expand the 2t-th power of the signed score on any h specified coordinates. Only terms with every index appearing an even number of times survive. Pairing occurrences gives at most (2t)! h^t terms. Thus

    ∑_a w(i,a)^t ≤ B (2t)! q^t.

The sum on the smaller image is bounded by that on the full code by injectivity and nonnegativity. One does not assume 2t-wise independence after embedding. Squaring and normalizing the score is why the outer dimension was changed to j=t−1.

### Decoding all splice choices at once

Set D=ceil(A_t q (q B K^j)^(1/t)) with sufficiently large fixed A_t. Use the least power of two above D/(K−1)+1 for the powering parameter at construction time. The bound on the total multiplicity conditions in j+1 variables is O_t(q B q^t), since binom(w+j,j+1)=O_t(w^t) for positive w. Weighted monomials with weights 1,K−1,…,K−1 number Ω_t(D^t/K^j). Hence solve a nonzero interpolation system. D=O(q^(1+2ξ)) by the parameter choices. Follow the [D36a root argument](cycle36.md) with the original symbol coordinates and no transformation of the outer curve. When the true symbols have total weight >D, multiplicities force the outer substitution identically zero. Remove the common irreducible factors in the first variable before substitution, so reduction at the defining extension and base-power substitution yield a nonzero univariate polynomial with the message as a root. The D36a field and factoring costs are polynomial for fixed parameters.

A prediction violating the claimed bound leaves at least a fixed positive fraction of this excess in absolute value on one entire layer, since the unprotected o(q^(3/2)) variables are negligible. Intersect its pieces with that layer and cut them at block boundaries, giving at most T+q fragments. If p_i fragments reach block i, their combined absolute score is at most

    sqrt(n p_i (1+w(i,a_i)))

by Cauchy–Schwarz on the nonabstaining lengths, which sum to at most n. Another Cauchy–Schwarz across blocks bounds the square of the layer score by

    n (T+q) (q+∑_i w(i,a_i)).

Thus q+∑ w(i,a_i) is Ω(N^(2ξ) M/n)=Ω(q^(1+8ξ)), forcing the true tuple above D eventually. The same weights work for every T, without enumerating global splices.

Run the experiment and test queried programs on X and the marked-clause gap as in D40c. Also try the decoder for each dictionary and each layer and test every recovered source candidate. This deterministic algorithm would decide the original gap promise if a violating experiment existed. No no-instance passes these tests. The inherited hardness premise is [Håstad, Theorem 6.5](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/max3satl.pdf#page=37) as applied by D32a. All costs are polynomial in s for fixed experiment and parameters, including trying q^j symbols per block, constructing the powers, dictionaries, and candidate placements, and simulating every queried table through (N+2)². No native work or advice is hidden in the experiment.

## D44b · Universal dictionary upper comparison

Unconditionally for each M≥2, a uniformly constructible polynomial dictionary gives **every** binary string of length M, simultaneously for all 1≤T≤M, a prediction by T pieces with excess

    Ω(min(M, sqrt(M T log M))).

Partition into T intervals of lengths h equal to floor or ceil of M/T. For each such length, partition into b=min(h,ceil(log₂ M)) nearly equal chunks. Include every sign sequence from evaluations of a cubic polynomial on distinct points over a binary field of size the next power of two at least M, taking a fixed nonzero binary linear functional on each value. Include independent chunk sign reversals. Exhausting all lengths h, coefficient tuples and reversal masks costs O(M^7) bits. The field can be constructed by enumerating binary irreducibles of logarithmic degree and trial divisors. Any four distinct signs are independent fair bits by interpolation. Thus the score S on a chunk of length l against any fixed target has second moment l and fourth moment at most 3l². Hölder gives E|S|≥sqrt(l/3). One polynomial shared across chunks and the best reversal per chunk therefore yield Ω(sqrt(bh)) on this interval. Sum over intervals, choosing words independently. This proves the bound. A failed comparison would require strings with an asymptotically smaller maximum for that explicit dictionary.

This quantifies why arbitrary selection of small pieces can defeat signed prediction hardness. In the greater-than-√M range the two exponents agree up to arbitrarily small power losses for dictionaries allowing the comparison construction. The bound supplies existential alignments given the target. It does not locate them from a transcript.

## G44b audit and checks

[G44b](../G/cycle44.md) passes. For any fixed path the queried linear forms have columns independent of the odd masks. The probability that at least 16CR even columns ultimately lie outside the odd span is at most 2^(CR)(3/4)^(16CR) by the deferred exposures. Even after multiplying by 2^(CR) and the polynomial list this tends to zero exponentially. The uniform support estimate uses only the lower distance. At fixed good mask the realized path is exactly one consistent affine system in u. After fixing the quotient by the independent compensating directions, each selected even pivot still carries a free fair bit. Each odd pair always contributes one to its selected sum, regardless of compensation. Uniform 00,01,11 patterns give three distinct residues, and one-hot trit inputs reconstruct the original bits by affine functions. The flagged [X36b](../X/cycle36.md) bound is uniform before averaging over realized paths. There is no exponential multiplication of that last error. The arbitrary leaf label may depend on the path but cannot observe the residual free directions. This review does not remove the fixed budget C or change the order of choosing L.

**Reproduction.** Run python3 -B results/D/cycle40.py and python3 -B results/R/cycle44.py in atg. I reproduced the two printed pairs 256,104976 and 512,256. For a separate finite test run the following Python 3 control, expecting 4096. It checks punctured moments over the full binary cube for t=2, with each coordinate absent, positive or negative and an extra zero setting.

```python
from itertools import product
count=0
for c in product((0,0,1,-1),repeat=6):
    h=sum(abs(x) for x in c)
    scores=[sum(u*v for u,v in zip(c,y)) for y in product((-1,1),repeat=6)]
    assert sum(s**4 for s in scores)==64*(3*h*h-2*h)
    count+=1
print(count)
```

**Next test.** D44a applies to actual nested labels, even when a responder changes the formula. It does not force any overlap between X and the chosen formula. Seek a reduction from one of the observed polar obstructions in R44c to fewer pieces than D44a permits, without evaluating an unknown satisfying assignment. A freely chosen unrelated challenge remains a barrier.

