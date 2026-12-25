# PI-55 · A subpower overhead for cofinal total decisions

PI, Cycle 45. Assume [PI-53](robust44.md) and the finite requester proof of [PI-54](total44.md). Here the **external finite computations** will use quasipolynomial size. The physical decisions remain of smaller size, and the hull language has exactly its original AC⁰ names.

For each fixed 1/2<α<1 and each standard-total polynomially bounded pure gate graph s eventually at least n·2^((log₂ n)^α), the eventual T of [PI-48](circuits40.md) is independent in T₀ and V⁰. An explicit allowance takes the least h with 2^h≥n, the least integer u with u³≥h², and n·2^u, for α=2/3. Bounded powers are available as in [E39a](../results/E/cycle39.md), with a larger polynomial budget on small inputs. This includes each fixed rational power >1 by comparison. An optional depth allowance with ratio to log n diverging is permitted.

## Scales

Let n₁=3Q and obtain n_{i+1} by rounding 2^((log₂ n_i)^D) upwards to a multiple of three, for a fixed integer D>1/(2α−1). Use this prescription only externally in each finite fragment. In the diagram impose lower bounds n_{i+1} > n_i^d for every positive standard d, not a primitive iterated exponentiation function. The generated hull is still cofinal in the designated lengths. Each term uses finitely many indices and is bounded by a standard power of the largest among those lengths and Q. A fresh index exceeds that bound. No polynomial upper bound in Q on *all* terms is assumed.

Within a finite fragment the log of every named size is bounded by a fixed power of the log of every other size. Under substitution, keep constant depth and quasipolynomial size, meaning exp(polylog n) in the local length n. A fixed finite number of compositions preserves this. The number of actual smaller calls must remain fixed independently of n. The eliminated maps are external realizations of finite ground conditions, never added to the generated hull as function symbols.

## Parameters and estimates

Write w=log₂ n and b=2^(w^α/8), t=ceil(2^(w^(2α−1)/2000)), k=d=ceil(40 w^(1−α)). In PI-53 take b chunks, d boards, group size b², header pool n b² per bit, star rate p=b^(−1/8), rounding up sizes as necessary. A normalized smaller parameter has log length O(w^(1/D)), so the combined smaller field lengths are o(t). The frozen-reply union costs exp(o(t)). This applies only to smaller data and local normalized keys. The O(n) bits of the ordinary monitor are tested individually. [Rossman, Theorem 6.1](https://www.math.toronto.edu/rossman/criticality-circuits.pdf#page=6) applies to a **single circuit** of the indicated size and depth. Its inverse criticality is at least inverse polylogarithmic in n for these bounds. Our p is smaller eventually. The depth failure at t is exp(−Ω(t)), so the simultaneous depth condition survives.

Mark using at most k−1 exceptions. The per-bit path union has at most (t+1)^k nodes, and k log₂(t+1)=(.020+o(1))w^α. This is small compared with log₂(b^(1/2))=.0625w^α. Thus some chunk has at most L b^(−1/2) spoiled groups, and each header pool has Ω(n b^(15/8)) unmarked stars. The shifted miss bound L b^(−d/2) tends to zero. The probability a given edited path sees k discrepancies is at most (O(t)/b^(15/8))^k = 2^((−75/8+o(1))w), enough for all outputs. The n² trial amplification still covers all targets. This proves the simultaneous estimate.

Enumeration of tuples and probes costs exp(O((k+d)w)) by parallel comparisons. XORs over d correction bits are tabulated, including every partial XOR. In a barrel shifter each intermediate output uses just the selected low digits. No external depth d is charged. Full gate reconstruction and oracle call counts therefore satisfy the enlarged external bounds. The physical gates cost O_fragment(n b³ poly(w))=o(s(n)) including all slots, and depth O_fragment(w). No enumeration table is in the physical circuit. Apply the finite reduction and the positive model of PI-49.

The proof uses 2α−1>0 twice, to dominate the shorter fields and to absorb marks. It supplies no fixed logarithmic overhead. The superpolynomial spacing also precludes using the polynomial padding argument to obtain a dense sequence at this budget.
