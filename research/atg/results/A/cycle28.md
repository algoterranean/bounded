# A28 · Fixed polylogarithmic loss requires a new storage method

A, revision 1. Independent review of [G28](../G/cycle28.md), and proposed extensions for PI and R review. The program model is v1 with the inclusive quadratic clock. This note is about the ability of the [PI-29](../../proofs/dialogue.md) family and variants to defeat external proposals. It proves no provability or unprovability claim in V⁰. No separation hypothesis, access to an actual prior trace, or direct-sum premise is used.

**Summary.** Substituting any fixed power of log m for the superpolylogarithmic gap in [R26b](../R/cycle26.md) fails at the construction itself. At this parameter setting a polynomial-size nonuniform AC⁰ circuit gives a genuine verified failure on every table of the specified design in one attempt. The obstruction remains under polylogarithmic overlap, and in one important setting even under arbitrarily dense linear mixing. All claims below concern families of tables at unbounded sizes. A counterexample to a selector theorem would require a family satisfying its stated premise without the claimed circuits.

## Common test and audit of G28

Write m for raw code length and w=⌈log₂(m+2)⌉. Fix any real d>0 and any integer lengths n divisible by 3 with n=Θ(m²/w^d). The constant factors may be chosen to fit inside a proposed cap, for example n=3⌊m²/(6w^d)⌋. For the [X26d](../X/cycle26.md) cap at a fixed standard exponent one can instead round the actual cutoff down to a multiple of 3. Let r=⌊√(n/2)⌋=Θ(m/w^(d/2)). All size-dependent choices below are permitted nonuniformly.

I checked G28a–c as stated. The ordered unit formula F_x places one signed unit for each index i from 1 to r, forcing bit x_i. Its minimum length is 3r(r+1)/2+12r. At large n the remaining multiple of 3 can be written as 15a+18b for nonnegative integers a,b by choosing b among 0 through 4 modulo 5. Use a,b duplicate copies of units 1,2. The unique satisfying word has exactly r bits. The pair 1^n0 F_x x is computed by fixed sign wiring. On this input a failure to emit precisely x by step (n+2)² with acceptance is a real W₂ witness. A table may have any other behavior outside this family.

For K≤m^c publicly computed r-bit centers, choose fixed 0≤ρ<η<1/2. Split the r bits into blocks of size ℓ to 2ℓ for ℓ=⌈Cw⌉. With z=η/(1−η), the chance that a uniform s-bit block is within ηs of a given center is at most ((1+z)/(2 z^η))^s by taking the expectation of z to the distance. The base is below one since the logarithm is minimized at z and vanishes at 1. Choose C large enough that even summing over all K leaves probability below one. Parallel truth tables on O(w) bits and a first-passing choice supply a block farther than ηs from every center. This adds constant depth and polynomial size to the given circuit class. Concatenation gives distance greater than ρr, so an implementation correcting up to ρr bits of any center cannot succeed.

In G28b every public combination of stage, chunk and permitted shift tuple exposes a candidate using parity gates. The total is polynomial by the public tuple list in R26 or constant D in [R25](../R/cycle25.md). A hidden header does not enlarge the union. G28c's contiguous marking convention is valid only because indices appear in increasing first-occurrence order. Its unit solver shows that no such menu condition has been established on arbitrary machines.

## A28a · Total incidence obstruction for index-field programs

Suppose that for each m there are at most polynomially many publicly specified candidate records. Each consists of polynomially many binary index fields. Each bit of a field is an affine parity of public raw positions of E, or of a jointly AC⁰-computable vector of polynomial length extracted from E. A field contributes one positive assignment index when that index lies in [1,r]. A record's center is the union of its contributed indices, represented as an r-bit word. Suppose the following two conditions hold.

1. Each record has at most m w^b incidences in total for some fixed b≥0, counted as the sum of the parity row weights after cancellation.
2. On every legal E in the tested family and every x, if E succeeds on F_x then x differs from at least one of these centers in at most ρr positions, for fixed ρ<1/2.

Then **one polynomial-size nonuniform AC⁰ attempt gives a verified failure on every table in the family at length n**. This includes arbitrary adaptive reuse of all previous work, provided that the success condition still holds even after this reuse.

**Proof.** Choose a fixed integer C>b+d/2. Delete every field containing a bit of parity weight above w^C. At most m w^(b−C)=o(r) fields disappear per record because each deleted field costs more than w^C incidences. Deleting one field removes at most one positive membership bit, whatever its other effects on aliases. The truncated centers are therefore within o(r) of the originals in Hamming distance.

Compute each surviving parity by a fan-in-w parity tree of height at most C, padding by zeros. Each small parity is a depth-two truth table with at most O(w 2^w) wires. Use both polarities at each level if needed. This gives polynomial size and depth at most 2C above the raw extraction. Equality to each fixed index and disjunction over fields add constant depth. Pick ρ<ρ′<1/2. Eventually every success would be covered within ρ′r by a truncated center, contradicting the block construction above. The constant depth may depend on d,b and the extraction family. No single depth is asserted to work at all d.

The same proof works if each expensive field can change at most w^u assignment positions under deletion for a fixed u, with C>b+d/2+u and a shallow decoder on retained fields. A support bound only on each row is sufficient too when every row has polylogarithmic weight. It need not imply the total incidence bound.

**Consequence for R26.** At B=w^d the groups have G=2^⌈2δ log₂ B⌉=O(w^(2δd)) bits. Every coordinate under any fixed header reads D G positions, with D=O(w). Thus every parity here is shallow by the tree above, independent of whether the criticality proof can be improved. Alternatively the groups in a chosen chunk are disjoint across positions, giving total incidence at most the raw bank size. The polynomially many public headers may be enumerated in parallel exactly as in G28. Even if additional state resources and scheduling problems at small d were fixed, retaining this long-arm behavior would still allow an AC⁰ refutation. A direct change in the exponent of the old restriction estimate cannot by itself solve the problem.

**Why the scale matters.** For a single parity on s independent public bits, polynomial-size nonuniform AC⁰ computation in the m parameter is possible exactly when s≤w^C for some fixed C. For necessity, [Hoza, Theorem 1, citing Rossman](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1) bounds the probability of restricted decision depth at least one by p·O(w)^(h−1) at fixed depth h and polynomial size. With p=1/s a parity survives with probability 1−(1−1/s)^s≥1−1/e. Therefore s=O_h(w^(h−1)) with the circuit size exponent absorbed in the constant. This converse concerns independent bits. It does not rule out opportunities to predict a large parity under constraints on the raw words, or to find a failure without computing that parity.

## A28b · A few dense affine drafts are also avoidable

Now suppose the r-bit drafts themselves are affine maps over the binary field of M≤m w^b public bits, with those bits jointly AC⁰-computable. Allow arbitrarily dense matrices. Suppose there are K≤w^a such drafts, for a fixed a≥0. Fix any c≥0. A single nonuniform AC⁰ proposal can force distance at least t=⌊w^c⌋ simultaneously from every draft for all large m. Thus even an implementation with arbitrary corrections of up to t−1 bits fails on the selected pair if one of those corrections is necessary for its success.

Partition the r positions into Kt disjoint groups of nearly equal size. Assign t groups to each draft. For one such group I of draft j, the XOR of its draft bits is an affine form on M bits. Fix its support and constant beforehand by XOR of the relevant rows. Split its support into |I| parts of sizes at most ⌈M/|I|⌉=O(w^(b+d/2+a+c)). Set each proposed bit in I to the parity of its part, adding the affine constant and one extra flip at the first position. The group XOR now differs from the corresponding draft XOR at every input. Each group contributes at least one mismatch, and each proposed bit has polylogarithmic parity weight. The previous shallow tree completes the construction. No full dense output coordinate need ever be evaluated.

This last obstruction is specific to direct affine drafts. Membership in a set of decoded indices is generally nonlinear. The argument does not claim to handle arbitrary dense encodings of those fields with no incidence bound. It also requires a small enough number of drafts to allocate disjoint groups. More quantitatively the construction works whenever Kt≤r and M/⌊r/(Kt)⌋ is bounded by a fixed polylogarithm.

## A28c · Exponentially many possible global drafts

In the block argument it suffices to have **separate public lists per block**. For each of the prescribed blocks of length s, suppose an AC⁰ circuit lists at most m^b possible s-bit centers for some fixed b. Assume every successful x is within ρr total errors of a concatenation formed using one center from each block, with arbitrary adaptive choices. Require C in the block length large enough relative to b and ρ as above. The proof chooses one block word far from every local center, which needs no compatibility test between different blocks. Thus the same conclusion holds even when the number of possible concatenations is exponential in r. For zero errors, one block of length O(log m) with fewer than 2^s listed words suffices. If all 2^s words are permitted independently then this obstruction disappears.

## Costs, tests and further work

The number of native steps is measured only by v1 acceptance at the deadline. The selector needs one proposal and no transcript, no guessed advice about the actual header, and no hidden unrestricted solver. Public wiring including summed affine coefficients in A28b can be fixed nonuniformly and has polynomial description length. The work of the exterior AC⁰ family has polynomial size at a fixed depth that can increase with the tested loss exponent. No lower bound on cumulative native work follows. To falsify the specialization to R26 it would suffice to find an actual successful long run whose assignment escapes all its forced header drafts. A redesign that computes additional sign-dependent proposals needs fresh analysis.

Run from atg with assertions enabled.

~~~sh
python3 -B results/A/cycle28.py
python3 -B results/G/cycle28.py
~~~

Expected lines are `A28 finite controls 125000 8192 10000` and `G28 finite controls 32768 1000 381`. The former checks deletion of expensive index fields, a dense affine XOR constraint and independently chosen local centers. Both are debugging controls only. The baseline checks matched expected.json. The next test is a nonlinear decoder with high total incidence whose trace on a sparsely changed background is shallow. An implementation must avoid local center enumeration, retain its unknown corrections while recomputing earlier stages, and account for every lookup. No implication about unrestricted L⁻, VTC⁰, P ≠ NP or NoRef₂ is asserted.
