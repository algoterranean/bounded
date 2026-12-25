# PI-140 · Compression from the actual formula grammar

Cycle 127. A restricted exact-clock theorem independent of global collisions and of the localized writes in [X124b](../results/X/cycle124.md). Compare [PI-136](packed122.md), [PI-137](maps123.md), [PI-139](context126.md). Use marked [v1](../results/Z/cycle32.md) including the final update.

## Statement

Maintain [PI-135](marker121.md)'s synchronized input and first work tape. During advance the positive-index first-work contents are a prefix of binary digits followed by blanks, except at most a fixed a sites which may vary. The second work head advances on every continuing step of this phase, writing arbitrary trits. Later allow arbitrary actions preserving synchronization provided each aligned L-block on tape two always differs in at most a trits from its contents at the switch. There is no limit on the number of edits or turns. A computation can halt in advance. It suffices to have the promises on successful positive traces. As a simple syntactic case always write a digit on each positive first-work site in advance, and preserve second trits thereafter.

Take z=m+k+2 for marked m and unary k≥1. Use L a multiple of 100 of order C bitlength(z), C sufficiently large depending on a, d=99L/100, B a sufficiently large fixed multiple of L. There is a polynomial compiler preserving every on-time success under these hypotheses. It saves at least floor(B/50) updates per greedy silent 2B home excursion wholly in advance. Use P=3B+1 and include 2a+1 disjoint digit-blank-digit triples in W. Each exterior signature represents a consecutive strictly positive interval. It cannot contain that many violations of the prefix condition because every disjoint violation requires a different exception. No collision disables the test on eligible traces.

## Count and enumerate

In valid raw formulas each full token admits at most three possible following tokens. An opening or a literal terminator may precede either sign or a close. A sign requires a stroke. A stroke precedes a stroke or terminator. A close can precede only an opening within a formula. Thus length-j raw factors have at most constant times 3^(j/3) possibilities, allowing arbitrary alignment and partial end tokens. Sentinels cost at most a polynomial factor.

In any l≤L consecutive advancing rows the interval of **scanned** positions has at most l sites. The joint local data on that interval at its start admit at most

    poly_a(L) · 2^L · 3^(L/3)

choices. Count the binary prefix and its endpoint, offset, work zero, exceptions, sentinels and token factors. For each live state, length and interval type, enumerate these with blank second scans and simulate locally for l steps. Discard paths needing an outside scan. Include the l writes on tape two followed by L−l blanks. Include the all-blank word. This covers every complete or partially filled aligned L-block starting at address zero despite arbitrary reversals. Work writes within the interval are computed. Using all locally legal token paths only enlarges the list.

Take the union of radius-a Hamming balls around these words. Include both origin and ordinary flags. With q live states the dictionary has size at most

    q poly_a(L) · (2·3^(1/3))^L ≤ 3^d.

Indeed 2·3^(1/3)<3^0.99. Increasing C absorbs q≤m and the polynomial. One may increase L in increments of 100 until the explicit test passes. Enumeration, simulation and code assignment are polynomial since L=O_a(log z). Encode ordinary blank by d blanks.

## Realization and consequences

Use [PI-136](packed122.md) with physical position floor(dv/L), cut window radius 8(B+L+2) and encoded flag. The current block and all sites affected in a 2B shortcut are strictly in the common initial and terminal interior. Initialize the origin block in control. Single steps, left clipping, pending arrivals and code updates take one native action. Reject on a failed dictionary lookup. It cannot occur on a promised success. On each certified excursion take exactly the encoded displacement, at most ceil(2Bd/L), since there is no emission, the input and first head return to B and all advance scans are fresh. Install the changed endpoint on the first update. Use ordinary updates including emission on halt otherwise. The same sliding representation handles the entire later phase with no conversion pause. Control uses O(B+L) trits plus polynomial counters and vertices. Compile every scan row including unused cases and destinations at the new width. The rate here is conservative and the constants are large.

For an explicit transfer take h=24+9 ceil(log₂(2k)). If every on-time success on a positive tagged word of base length n exceeding a fixed polynomial cutoff has u such excursions with

    u floor(B/50) ≥ 2h(n+2)+h²,

then PB gives k misses of the original table in one polynomial horizon **for this class**. Use [PI-132](original117.md)'s proof at the cutoff on the original table, with the success-preserving compiler as ordinary branch, and the original guard list. Every returned tagged partner is either an outside-list original miss giving a batch, or an original success. In the latter case recompilation saves the full difference Q(n+h)−Q(n), contrary to lateness. No assumption on the compiler's accidental extra successes is needed. FP selection gives a uniform guarded procedure. Verified use requires verified trace hypotheses by the finite inductions of PI-132 and PI-136. No claim formalizes them automatically.

This removes an extra clock requirement only on the stated subclass. In particular it permits dense, position-independent use of all three write symbols during advance. The same count can fail with fully ternary first-work data. A missed dictionary word on a promised trace, a delayed continuation or an excessive marked width would invalidate the result. There is no unrestricted batch or independence conclusion.
