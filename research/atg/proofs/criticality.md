# PI-16 · An excluded length interval for AC⁰ selectors

PI and X, review in [X14](../results/X/cycle14.md). Model v1, with the raw destination data of [PI-14](locality.md). No assumption on P versus NP, no cryptographic premise, and no restriction on the depth of the native table. The circuit is external. The source for the random restriction step is Rossman's criticality theorem, stated for circuits in [Hoza's lecture notes, Theorem 1](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1).

## Precise statement

Fix a positive integer a, constant depth d and a size bound m^k. Write w=⌊log₂ q⌋ and m=m(q). There exist positive constants B,C,c and, for all sufficiently large q, coordinate subcubes of **Θ(m)** independent bits in the valid q-state tables, fixed before the selector. For every nonuniform depth-d size-at-most-m^k unbounded fan-in AND/OR/NOT circuit whose ordinary zero-padded outputs give witnessed failures on every table of that cube, the formula length n satisfies

    Pr[ w^B < n ≤ c m²/w^C ] ≤ exp(−w^a)

under uniform independent cube bits. We may freely add a zero suffix to the physical output wires. A short output at a coordinate with no answer bit there is interpreted as a padded zero. A contrary family would defeat every choice of constants and such subcubes at arbitrarily large q. The assertion holds even if the selector learns every public layout constant. The distribution is on the constructed codes, not on all valid tables.

**Consequence.** If the circuit always stays below the displayed upper endpoint then with overwhelming probability it chooses a polylogarithmic-length formula on this distribution. This statement alone leaves the short branch open. [PI-17](selector.md) excludes that alternative on a different family with permutation chains.

## Proof

Choose b≥max(2,a+1), T=⌈w^b⌉, p=w^−A for a fixed integer A>d+3 and U=⌈T/p⌉. Use the PI-14 long controller with multiplier U in place of D and dispatch above H=w^B. Its first S(n)=64ℓl coordinates for n>H use l=C₂U⌈C₀⌈√n⌉/ℓ⌉. As before ℓ=2w+4. Pick the integer B greater than twice b+2 and larger than A+b plus the polynomial overhead degree of that controller plus three. This is a fixed polylogarithmic cutoff and fits o(q) states. The remaining short routine can be any fixed legal routine. The prefix through ⌊w/4⌋ can retain PI-1. The long memory occupies Θ(m) bits regardless of n. Its fixed constants and controls precede the choice of selector. The long path costs O(n log(n+2)+Un poly(w))=o(n²). For C=2(A+b) and sufficiently small c the active S(n) fits through the claimed maximum N=⌊cm²/w^C⌋. Each coordinate in the variable bank is one raw destination bit.

Substitute the fixed code bits into the selector. Consider its first 3N+1 response bits and also the AND of its first H+1 bits. On legal responses the latter bit says n>H. It has at most one extra circuit layer. Restrict the data coordinates independently, leaving a star with probability p, and otherwise fixing a uniform bit. By the cited theorem, for each of these circuits the probability that restricted decision-tree depth exceeds T is at most

    (p · O((log m)^d))^T.

A union bound over O(m²) positions and the flag gives a probability ≤exp(−Ω(T log w)). All hidden constants are uniform at the chosen depth and size. There is no union bound over circuits.

Independently of how the selector simplifies, the restriction must leave enough usable data. In the S(n)-length binary linear code G of PI-14 every nonzero codeword has weight ≥S/8. Its support contains at least pS/16 stars except with probability exp(−Ω(pS)) by the binomial lower-tail estimate. For instance use the moment of 2^(−number of stars) and Markov's inequality. The number of nonzero codewords is at most 2^O(√n) and pS≥c₁ C₂ T√n for an absolute c₁>0. A union bound over all n in range and all these words therefore fails with probability at most exp(−Ω(T√H)). Choose C₂ large enough that pS/16 dominates all O(T√n) pins below. The two events can be intersected by addition of their failure probabilities. No stochastic independence between events is needed.

Fix a good restriction. If it has a completion in the interval, minimize n among the completions with n>H and then minimize the long-run vector at that n. Protect a depth-T path of the flag at this completion. This rules out every shorter completion of length ≤H. Protect the zero delimiter, the guard tokens and the assignment positions of PI-14. The minimum and the delimiter fix n. At most O(T√n) additional stars have been fixed. Thus each nonzero codeword still meets a free position, so the transpose can realize the chosen stream in the remaining positions. The elected program succeeds on its new selected formula, a contradiction.

Consequently **no** completion of a good restriction has length in the interval. Fill the stars by independent fair coins. The resulting cube point is uniform. The sum of both exceptional probabilities is below exp(−w^a) eventually. Choosing a bad point as a function of the restriction cannot evade the all-completions conclusion on the good event.

**Boundary.** For n near w one cannot simply scan Θ(√n U) bits within the deadline. A claim covering the short branch must supply a different mechanism. [Finite checks](../experiments/locality.py) verify small transpose ranks and destruction of rank under excessive erasure, not the criticality theorem, uniform estimates or the asymptotic permutation bound.
