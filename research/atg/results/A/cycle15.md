# A15 · Independent review of the PI-17 short branch

**Verdict.** The revised argument passes for nonuniform polynomial-size constant-depth AND/OR/NOT selectors with ordinary padded output, required to return verified failures on the entire constructed family. Use independent uniform permutation chains and terminal words. For fixed depth and size exponent the short probability is at most polylog(W)/W. This result uses neither an average-case assumption for permutation multiplication nor a lower bound for general polynomial-time selectors.

### Model and source check

[Original report TR24-107, §1.1](https://eccc.weizmann.ac.il/report/2024/107/download/#page=3) uses the (1,1) entry on promised permutation matrices for PMM. Use the **PMM extension** in [§1.4, p. 6, following Theorem 1.6 (II)−](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6). The theorem proper treats sub-permutations. The extension gives a formula lower bound W^Ω(d k^(1/(2d+O(1)))) for the permutation promise. With k=log* W, any fixed d eventually satisfies d≤log k. The exponent diverges. The report states this extension via a randomized reduction. This audit imports the stated bound. No appeal to monotonicity or bounded fan-in is needed. The [formula convention in §2.2](https://eccc.weizmann.ac.il/report/2024/107/download/#page=8) permits unbounded AND/OR and literal negation. A fixed-depth polynomial circuit on polynomially many inputs unrolls to a polynomial formula by duplicating shared gates and pushing negations to leaves.

Let w=⌊log₂ q⌋, H=w^B and e.g. W=⌊q/w^(B+2)⌋. Then m=poly(W), H=polylog(W), and H(k+1)W=o(q). Use one state per chain, layer and position. A permutation determines destination bits by OR over entries of the corresponding row that select that destination bit. Each matrix row has one 1. Terminal bits can control a single output action each, with all other fields legal. The short controller can mark the maximum index M on tape by walking out and back on unary names, then execute just M chains with one marker consumed per emitted bit. Stop when M is exhausted, including M=0. Below the fixed trie cutoff its normal answer takes priority. Above that cutoff, n>⌊w/4⌋ and O(n log(n+2)+nk)=o(n²). No H-step initialization is allowed on the shortest inputs. The long bank of [PI-16](../../proofs/criticality.md) is independent. Its estimate applies after fixing all short data and then averaging.

### Sensitivity at a dependent hybrid

Fix i. Write f for the original 3H+1 padded response bits. Overwrite terminal entries at the endpoints of chains 1 through i−1 by their respective bits of the **original** selected assignment, producing a hybrid. Obtain each bit by a disjunction over the possible unary delimiters n≤H, using position 2n+1+j for bit j with indexing from one and padded zeros. Arbitrary default zeros suffice when n>H. Write g for the prefix on this hybrid. Define Lᵢ as the set of positions in terminal word i where a single flip at the hybrid changes that prefix.

Hold everything except terminal word i fixed, including every permutation. As functions of that uniform word both f and g are polynomial-size AC⁰, since earlier endpoints are now constants. At any word,

    Lᵢ ⊆ Sens(f) ∪ Sens(g).

Indeed if flipping a coordinate preserves f, it preserves all earlier overwrite values. The new hybrid then differs only at that coordinate, so a listed flip changes g. This avoids treating the hybrid itself as uniform. For each Boolean output, leave stars independently with probability p and fill all other positions from a uniform input. A sensitive bit surviving as a star certifies nonconstancy. Hence E[1−(1−p)^s]≤p·O(log S)^(D−1) by [criticality, Theorem 1, depth D and size S](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1), where s is the pointwise sensitivity. Divide by p and let p decrease to zero at fixed W. Summing over the two prefixes yields E|Lᵢ|≤M₀=polylog(W), uniformly in the fixed background.

Every original short response forces an endpoint in some Lᵢ. Otherwise each successive edit preserves the prefix, including the entire original pair because its length is determined by the delimiter and maximum index. At the end the modified table succeeds on that very formula, contradicting correctness on the modified code. No claim of independence between a selected assignment and terminal data enters.

### Exact amplification and quantitative bound

Fix an index i. On an arbitrary input chain π₁,…,π_k relabel by λⱼ=σⱼ πⱼ σ_{j−1}^{−1}, viewing matrices as forward maps. Draw σ₀ uniformly fixing 1, all later σ independently uniformly. Draw all remaining background independently. The λⱼ are independent uniform permutations. Conditional on them, σ₀ is still uniform on its stabilizer, since for every σ₀ the other σ are uniquely determined. For a YES chain the test σ_k(1)∈Lᵢ is exactly the endpoint event. For a NO chain the original inverse product sends 1 to a point other than 1. Applying σ₀ sends that point uniformly off 1, and applying the relabeled product then sends it uniformly off the relabeled endpoint. This remains true conditional on the background and list. The list sees only the relabeled input and independent background. It must not see the relabeling coins separately. Earlier chain endpoints may be precomputed as constants, and the i-th endpoint is never computed to produce Lᵢ. Every test after fixing coins is polynomial-size AC⁰, by forming W candidate flips in parallel.

Set a=M₀/(W−1), increasing M₀ to at least one. Every NO input passes with probability ≤a. Every YES input passes with the identical probability pᵢ=Pr[endpoint i belongs to Lᵢ]. If pᵢ≥4a at arbitrarily large sizes, combine independent copies as follows.

1. OR ⌈1/a⌉ copies. YES passes with probability ≥1−exp(−4)>.98. NO passes with probability ≤1−(1−a)^⌈1/a⌉<.65 eventually.
2. AND ⌈10 ln W⌉ copies of that OR. YES passes with probability ≥W^−0.3, NO with probability ≤W^−4.
3. OR W copies of that AND. YES failure is ≤exp(−W^0.7), NO acceptance ≤W^−3.
4. AND W² copies, then OR W² independent copies of the result. YES failure is ≤(W² exp(−W^0.7))^(W²). NO acceptance is ≤W²(W^−3)^(W²).

Both errors are exp(−Ω(W²)), enough for a union bound over (W!)^k promised inputs. Fix one successful collection of coins. The resulting polynomial-size constant-depth formula contradicts the cited PMM lower bound. This works uniformly over i and over allowed selectors by choosing a violating one at each bad size. Consequently

    Pr[n≤H] ≤ ∑ᵢ pᵢ ≤ 4H M₀/(W−1) = W^(−1+o(1)).

A shorter amplification OR ⌊W/(8M₀)⌋, AND W², OR W² suffices if pᵢ≥100 M₀ ln W/W. The five layers above remove the extra logarithm. Combined with PI-16 the short bound excludes the specified capped selectors. The argument still admits longer responses outside the covered interval.

### Cross-check against X14 and PI-18

[X14](../X/cycle14.md) uses the larger union of the f and g sensitivity sets as its actual list. The bound and reduction above apply unchanged. Its choice of smaller W pays for a separate chain copy for each M. In that implementation change every physical copy together. The three-stage amplification in X14 also passes, since its first OR misses a YES instance with probability ≤exp(−w³) and accepts a NO instance with probability O(w^−2).

**PI-18 passes for fixed fresh sequential implementations.** Put the prelude, threshold test and all variable native banks in the irregular J-state region of [R12a](../R/cycle12.md). Here J=Θ(q). Reserve a smaller absolute fraction for the long dictionary and reduce the constant in N=⌊c m²/w^C⌋ accordingly. The h-trie and H+1 dispatch come first. Only on n>H count to at most N+1 by O(w)-bit sweeps, clear scratch and rewind. This costs O(nw)=o(n²) there. On n>N enter the regular replay controller instead of the long routine. No menu or second dispatch is needed. Choose all constants for the depth after composing the physical encoding with the selector, since this adds only a fixed number of layers.

For a fixed regular row every field is public except possibly on completion of a word address. That row selects a statically specified word. The suffix load has a fixed high tag and, by K-alignment, low bits consisting of fixed padding, a leading 1 and the word bits. Thus every logical long or terminal bit may be duplicated many times, but each copy is a fixed wire. Permutation destinations are the same row ORs as before. Recompute **all** mirror occurrences on every logical edit. Apply criticality to independent bank coordinates after composing this encoding. There is no independence claim about physical code bits.

[A12a](cycle12.md) now applies on n>N, where the replay guarantee holds. For a fixed multitape implementation starting with the ordinary sequential code, blank work and no advice, producing the verified selector output in time T, this gives

    T ≥ Ω(n²/(L(n)²G(n))) ≥ Ω(m⁴/(w^(2C+2) log w)).

The last inequality holds by splitting n≥N into dyadic shells. It entails no upper bound on n. This event has probability ≥1−polylog(m)/m over the constructed family if the implemented AC⁰ selector is correct everywhere there. This argument provides no uniform implementation of arbitrary nonuniform circuits, and excludes neither stateful advice nor larger polynomial times.
