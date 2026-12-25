# PI-129 · Dense tests of transport on a common minimizer

Cycle 114, PI. Combine [PI-128](price113.md), [PI-126](path111.md) and [D94](../results/D/cycle94.md). Same v1 conventions, PB at Q. Fix positive integers c,d,C and a rational δ>0. Choose fixed r and polynomial P in |e|+k+2 for PI-128 so that its second alternative additionally has the following property. Take k≥2 since PB disposes of k=1.

For each of the ≥2k−j clean suffixes, at least ceil(j/k^δ) different positive words of lengths Ch+h<N≤b+h with that suffix are actual successes of this **same f**, each with

    V + y + 1 + (4B+7) floor(4t/M) > Q(N−h).

Here t,y refer to that successful trace, and the path score V uses B=c·bitlength(k+2), M=16B(k+2)^d. The scale deliberately depends on k alone. These need not be the late words of PI-128. More strongly, the actual PI-126 recompiler takes strictly more than Q(N−h) updates on these words. Its own first possible halt might even be after Q(N). The inequality implies the deficit test of PI-126. For large k, taking C large and fixed forces the deficit as a fraction of the full square to be small.

## State accounting

Compile f with those B,M. Inspect PI-126. There is exactly one simulated state in a live local configuration. All trits, offsets, counters, cut data and residues have k^O(1) combinations. During a probe retain the simulated configuration and constant probe data. Detecting a local repetition and following a long path to fill a row are external table-generation costs only, polynomial in s+k. No additional copy of a simulated state is needed in the running table. Thus the number of states is ≤s times a fixed polynomial in k. Compose with the ordinary virtual tag, paying another factor h+1. Call this table g. Neither r nor the degree of P occurs in the exponent of the state factor.

Enumerate every positive word of length at most Ch with one verifying answer each. Exhaustive search takes polynomial time since h is logarithmic in k, C fixed, and the number of answer bits is at most the word length. If all are compatible with g, insert the whole dictionary by D94a with state factor polynomial in k **independent of s**. Consequently the resulting capacity u is at most s k^A for a fixed integer A covering all constants at k≥2. Choose r≥A/δ and P≥k^A large enough also that Ch+3(Ch+k+2)(Ch+5)≤b₀. Then u≤U. Every one of the D(s,j,u)≥ceil(j/k^δ) errors through b guaranteed for this competitor is longer than Ch and defeats g. Thus its tagged version is positive, is a success of f by cleanliness, and satisfies the claimed strict test by the simulation guarantee.

If compatibility fails at F, repeat the conflicting unit of D94b with multiplicities Ch+1 to Ch+k. The k words are positive, longer than Ch, of length ≤b and all defeat g because its early emissions cannot be retracted. Append the same clean suffix to each and argue as above. No answer-length exception can occur on these long words.

## Scope

The FP and verified first-selector versions inherit the guarded result of PI-128. In the compatible case apply the challenger to the patched competitor. In either case any failed check of f success on a lifted word yields the original batch by the outside-list rule. Counts need only use the integer D computed from the cap, with the real-power comparison implemented by clearing the fixed denominator of δ. The integer lower bound follows from u D^r≥s j^r and u≤s k^A. If j=1, only one word per clean suffix is guaranteed. A hidden state product depending superlinearly on s or a collision of the forced suffixes would refute the proof.

A common table with many such successes need not have large intrinsic SAT cost. [E112c](../results/E/cycle112.md) shows the danger in interpreting high traffic, and PI-128 only controls **counts** of misses. The original program need not be a minimizer. This is not a proof of PB ⇒ Many.
