# PI-133 · Ordered profiles and separated raw disagreements

Cycle 118, PI. Use [PI-132](original117.md), [Z117b](../results/Z/cycle117.md) and [L117b](../results/L/cycle117.md). The raw difference test is informed by the run bound in [Nicol, Further Remarks on Separating Words](https://arxiv.org/pdf/2608.30928#page=1). Here the word is inspected in the arbitrary order of the actual program. The test must separate many selected pairs at once using one observer and permit right-sentinel dispatch with no delay. We give its full construction. No novelty claim is made.

## Theorem

Under PB at the original inclusive Q, take a valid e and unary k,J,w,D≥1, L≥0, with a fixed standard d≥1. There is a common polynomial bound in all supplied lengths for the following alternative. Either k distinct witnessed errors of e exist, or there is **one** witnessed positive F longer than L missed by e and its [A99a](../results/A/cycle99.md) shortening c. For at least k+1 of the 2k tags of PI-132 obtain, separately per tag i, one of the following columns.

1. A partner G equal to F.
2. A partner G of equal length and first-scan time, with the same joint profile as F, with more than D maximal intervals of ones in the bitwise difference F XOR G.
3. J partners of pairwise different lengths, all different from |F|.
4. J partners of length |F| with pairwise different first-scan times, each different from F's.
5. J partners of the same length and time as F with pairwise different joint profiles, each different from F's.
6. J distinct partners of the same length, time and joint profile as F, each differing in at least one but at most D intervals of ones in F XOR G.

Every partner is a positive word longer than L, sharing F's first and last L raw bits and c's state and scanned work trits at the first right-sentinel scan on the untagged words. At bottom use case 1, without requiring a scan. In **every** case e solves Gi through Q(|G|+h) while c needs strictly more than Q(|G|) there. The joint profile combines all delimited contiguous pre-sentinel row counts through w with all raw scattered binary subsequence counts through d. A distinct equal-profile partner differs in at least 2d bit positions by L117b. The time index of a scan here counts the transitions preceding it.

## Reversible edge accounting

For a binary word a of length n put a₀=0. At index t=1,…,n write uₜ(a)=aₜ XOR aₜ₋₁. The integer vector u(F)−u(G) is nonzero for distinct equal-length words. Its support comprises the changes of their bitwise difference, starting at zero. At most D runs of ones give at most 2D changed positions, since the last run might end at n.

Given a prime p and weights λ on its residue classes, compute

    Σₜ λ(t mod p) uₜ(a)   mod p

at the first right-sentinel scan. Track the coordinate modulo p, using actual input displacement, including a zero left stall. Remember the last scanned bit (zero on the left sentinel) and actual motion. On rightward arrival at a data position t add the corresponding contribution using the scan and remembered symbol. On leftward arrival at t−1 subtract the same contribution using index current+1. This includes arrival at the left sentinel. A stay has no contribution, nor does first arrival at the right sentinel. Each edge ending in data has net traversal one before that scan. Apply the pending arithmetic as part of the current lookup and issue the original work, input and output actions on the very same update. No physical cell, extra emission or preprocessing scan is needed.

## Match until a column fills

Follow PI-132 with Z117b's final-block trie. Retain one active tag per eligible F. At each match test first length, then time, then joint profile. Record a new key in category 3, 4 or 5 on the first inequality. On equality of all three tests freeze the column if case 1 or 2 applies. Otherwise record the actual different word in category 6. Freeze when any category collects J entries. Keep all witnesses. No more than 8k²J matches are needed if every such insertion is fresh.

For categories 3 and 4 avoid the stored nonzero differences in length and time. For category 5 avoid one selected nonzero pattern or subsequence difference for each stored profile. Track separate residues of length and time, the modular pattern sum of Z115b and the fixed-order subsequence counts of L117b. For each category 6 word choose one changed position of u. Avoid all nonzero distances from this position to the other changed positions for that pair. There are O(kJ(D+1)) numbers to avoid of bit length O_d(log(b+2)). The prime construction of Z115b gives a prime greater than 4kJ and polynomial in k,J,D and log(b+2) missing all these divisors. The selected edge position is alone in its residue class within that difference support. Consequently the folded vector of edge counts differs in that coordinate by ±1. Use PI-130's greedy weights separately for the edge vector and for chronological patterns. The resulting observations separate each stored key at its respective level. No match returned at the active tag can repeat such a key. At most k words can be active, so eventually one finishes all its columns.

The combined observer costs polynomially many states in the supplied data and log(b+2) at fixed d. Allocate a sufficiently large polynomial allowance P first, as in PI-132, then set b to cover all those marked tables. This also covers changes to the prime and weights. All earlier lists concern c before any switch or short repair. Supplied traces and sparse profiles, chosen keys and all observer tables are polynomial in this common bound. An externally correct FP selector supplies the algorithm. The verified transfer uses the guarded arithmetic, scans and explicit lists of the cited arguments and [PI-89](induction65.md). This is a paper argument, with the formal version retained for further review.

A reversed edge sign, a repeated key in an active column or a size factor exponential in D would refute the extension. The joint profile need not fix computation order. Even case 1 at every tag is consistent with the time allowance lost in D101. Thus no unrestricted implication or independence result follows.
