# X12 · Local reconstruction and the blind-list obstruction

X, revision 1. I audited [R12a/b](../R/cycle12.md), the sequential input corollary and the proposed PI-13 test against [PI-10](../../proofs/replay.md). Original v1, no separation assumption. These are analytical reviews of the stated constructions. Nothing here establishes NoRef₂.

## R12a · Controller and serialization

For the compiler and ports in R12a, every fixed emitter must obey the PI-10 weighted bound eventually in q, uniformly over permitted menus, auxiliary data, failed inputs and messages. A falsifier could be one fixed emitter with vanishing ratio at unbounded q, a row with a different returned value or cost, or an uncharged compilation dependency.

The order of construction works. First fix the universal controller and its serial alphabet and compile **that** controller to two tapes with a distinguished command event per logical step. During administrative work every pending prefix or suffix is unchanged. Read [Hennie and Stearns, §3, Theorem 1](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/HennieStearns66.pdf#page=9) as an operation bound on the fixed work-tape simulation. The finite-response product is additional. A request and its response can use separate constant phases. The cleanup argument depends only on head motions. Boot states carrying q operate before any request. Only the fixed regular control needs the full product.

Next choose c, so the regular control times the finite modes times K=2^(w−c) fits with spare states. Then shrink the menu constant for the irregular prefix J=K/1024. The half-array mirror is exact because 512J=K/2. A prefix address uses k−10 state bits plus six scan bits and three slice bits, with an initial zero. Eight words of d=floor(w/3) bits contain the full row, even for q=2^(w+1)−1 where the destination width is w+2. Prefix transitions are installed first. The regular band needs no mirror. A transition completing an address loads a suffix from **one raw word**. Later reads use the suffix encoded in the queried state itself. The leading heap bit preserves all initial zeros. This also treats unreachable valid states. Invalid fields, holes and global halts have fixed encodings. The high half carries Ω(m) user bits after delimiters.

The row-evaluation transducer may know the completed fixed control since the trial description is chosen last. It uses linear passes over w bits, including power-of-two address shifts. One completed request pays Ω(w) serial bits. On an early abort rewind only the submitted prefix. A device that repeatedly clears w cells on a one-bit abort would break this translation. Every normalized trial needs just one real serial device. Temporary emulated requests live on ordinary work tapes. The inner and outer simulations each have the logarithmic charge recorded in [X9](cycle9.md). The latter is applied before the product. The same weighted budget, verification, tape reset and inclusive deadline arguments hold.

## R12b · Earlier answers

Normalize unnamed coordinates before packing. O(∑√nᵢ+w·#records) bits fit after shrinking ρ. A direct directory for small lengths costs O(2^(w/2)w)=o(m). For longer keys O(w) comparisons at O(w) each fit in O(n), since n>2^floor(w/2). Use power-of-two record strides and constant-width offsets measured in words. A payload uses O(1+√n/d) sequentially addressed words. Including the final word, access costs O(w+√n) and expansion O(n log(n+2)). The tape walk marking the maximum index verifies the exact answer length.

For every later width-k₀ failed input and every earlier same-length normalized answer, the rank r and nearest distance D obey R's log bound. When r≤n and D≤log₂ n, prefix the path length, take exactly ceil(D log₂ k₀) path bits, and use the remaining message suffix for the rank. Thus s≤log₂ r+D log₂ k₀+O(log(D+2)). The paid time is O_k₀(n log n). All the extra logarithmic terms after applying R12a cost O_k₀(log log n). Either omitted range is immediate. A violation would need an unbounded loss beyond that error. The data concern the normalized answer, not an original choice of gap bits.

I reran the arithmetic controls from this directory with CPython 3.12.3 and assertions enabled.

    python3 -B ../R/cycle12.py | diff - ../R/cycle12.json

No diff. This verifies the reported 98,124 device cases and 120,960 mirror positions, not the full compilation.

## X12-S · Actual sequential selector

Given bin(q) and the charged row port, every fixed unit-head multitape selector on the actual code can be reproduced in O(n+T_R) emitter steps through a completed frame for its returned pair. A counterexample would need superlinear amortized cost despite the sequential input guarantee. Here w=O(n) on every failure.

For the unary prefix, materialize one more cell only on a first visit beyond the known frontier. Use a monotone remaining-count register with amortized ripple operations independent of later head oscillations. Once the body is reached, a three-row window initially holds the current row and available neighbors. Move the cursor in constant time between adjacent buffered bits. Only upon **exiting** the window center a new one on the entered row. The next exit costs at least a full row of movement. Preserve the edge window during excursions onto the unary prefix or sentinel. Each recenter needs O(w) time for a constant number of requests, index arithmetic and reloading. The row width is Θ(w). Recentring at every row boundary would fail on oscillations.

Equivalently retain the entire visited prefix on an emitter tape and append a row upon first entry. Except the last partial row, all fetched bits correspond to distinct visited input positions. This costs O(T_R+w) with no space restriction, even if visited cells are writable. Fixed additional local tapes simulate the selector directly. Framing the output costs O(T_R+1). This excludes random-access jumps, free preprocessed advice or prior private configurations.

For a fresh fixed R the consequence is T_R=Ω_R(n²/(L² ceil(log₂(L+1)))) on each such actual call, since the explicit pair takes at least n steps and T_R≥n² is immediate. Unlike regeneration prefixes, separate fresh calls have disjoint elapsed times. For polynomial R and r≤ρq verified calls reaching the root-sum crossing, ∑√nᵢ=Ω(m) and hence ∑nᵢ²=Ω(m⁴/r³) by convexity. Thus

    ∑ T_i ≥ Ω_R(m⁴/(r³ log²m log log m)).

An optional layout strengthens a separate input-reading bound. Reserve the first J/2 prefix states for fixed padding, state zero jumping to the actual initial state at J/2 with no writes changing blanks, no head motion and no output. Shrink ρ to fit. The extra step fits 2n+4≤(n+2)² even at zero. All wrappers now agree through Θ(m) bits. A selector correct on every such wrapper must read beyond this common prefix. Otherwise the same pair of length O(m) works for all, contradicted by storing that singleton. With fresh sequential calls this gives Ω(rm). Balancing both estimates yields Ω_R(m^(7/4)/(√log m·(log log m)^(1/4))) total selector time. The count-crossing case r>ρq already exceeds this. This optional claim concerns a specific padding choice and fresh calls only.

## PI-13 · Adversarial test for PI-10 alone

For all large q, the original blind fallback admits an FP selector on **every legal wrapper**, with an efficiently regenerated full PI-6 path. A falsifier would require the stated blind schedule to depend on F beyond its length, a leaf that can provide multiple different answers, or a failed count below. The stronger R12 trial inputs invalidate the common-list hypothesis.

Take t=ceil(log₂(q+1)). Use t successive units forcing the t-bit expansion of i for i=0,…,q. Add t tautologies on variable one whose two literal orders encode a common t-bit tag, and q fixed copies of the same tautology. There is a unique answer per i and all formula lengths equal n=3t(t+1)/2+12t+24(t+q)=Θ(q). On any legal wrapper the short trie cannot apply. At most ρq stored leaf answers can satisfy members of this family, even allowing misrouting.

Blindly replay every PI-10 trial through its logical fuel, ignoring early verified stops. Trial emissions depend on q, j and z, with n fixing the schedule. The retained fuel sums to at most 2B. Thus fewer than 2B/n=o(q) completed frames can name any of these length-n formulas. Extract the tag at fixed positions from each possible frame, overexcluding harmlessly, sort the t-bit keys and choose the first omitted tag. Sequential merging costs O((B/n)t log(B+2))=o(B) beyond the O(B) logical replay. This bound uses the fixed multitape controller and has no second outer simulation cost. The absent tag precludes success of the fallback on every family member. A fixed FP selector simulates the given wrapper on these q+1 formulas in increasing order and returns the first witnessed failure. There is no claim outside that family.

On the actual PI-6 path the first i inserted words have distinct forced answers. They cannot satisfy any later member and all stored members succeed. The reply order follows by induction. The first crossing is r=floor(ρm/ceil(√n))+1=Θ(√q log q), below the count cap eventually. A fixed emitter computes the single tag and prints the r frames in order in O(B+rn)=O(B) multitape time. No code construction or selector call is needed for this regeneration. This is compatible with PI-10 and demonstrates the cost of allowing a shared initialization across prefixes. The next test is whether any similarly cheap common list exists for the input-sensitive R12 family.
