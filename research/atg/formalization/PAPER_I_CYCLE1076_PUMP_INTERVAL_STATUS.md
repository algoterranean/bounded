# Cycle 1076 actual copied parse intervals

Owner verification with Lean 4.26.0: ten modules, 29 printed theorem axiom checks. All standard axioms or axiom-free. Independent replay requested; no claim yet of full forward pumping theorem.

Exact source SHA-256:
~~~
ea258f8056153f71df1223ed46cb5395fc12ab2073bb61c69fbb7212297885ba  PaperIPumpingInterval1076.lean
747bb565c37e369355d19f0b536b903ee65066ce705247195c88cadac5e27466  PaperIPumpingIntervalBounds1076.lean
75fe866178b425f044673743241948739135df7d208405b06d922ffda098ace9  PaperIPumpingSpanSelector1076.lean
11e9eae56113921b25da29ce5b26d101dc7f85ffd0c8f73fe4f11f0a1cd1454d  PaperIPumpingPlacement1076.lean
acac7a3f0e6fe7e4a7bc2d14e5a9c8e28be29ffd9fe6d5177344a326b3fa903d  PaperIPumpingPlacementExists1076.lean
6209a785f00026f2acb192923cfc4bfb465ef16be38f0709b9fb6fd055950f9c  PaperIPumpingSpanTable1076.lean
f96d07e93442f5ef5d354f230a203d48ed5064eecad76a0925658cc02612e1c3  PaperIPumpingSpanTableActual1076.lean
abb62d475b73baf32b9d96f42695c548dbae944148c85df214b10f4863ccdcff  PaperIPumpingRegion1076.lean
a77902c0250897f9697f1402d9c337fd7b2a5bc93ebe2fd82b13bd1a2e708aa2  PaperIPumpingRegionOrigin1076.lean
6a60e688c311529f69d185b66ecd582c250017e239bba3c5ef8ffe5adef0d48b  PaperIPumpingTerminal1076.lean
~~~

- Physical Point maps for the five actual repeated blocks, order/terminal and repeated bits, mixed endpoint strictness, all endpoints bounded by represented repeated length.
- Literal seven-case Placement in actual old language, exact semantics, uniqueness (positive hole forces disjoint left/right source blocks), bounds, totality from region.
- Literal old-source-span and physical origin table selector, bounded comprehension actual new span word, all literal bits exact.
- Actual source-mask region coverage uses Direct's proven laminar theorem and actual positive original spans; no extra laminar or placement hypothesis.
- Actual terminal span transport: mixed spans would contain a proper positive outer/inner subtree and cannot be one cell; same-piece terminal remains one-cell, same actual terminal rule, and repeated-word bit equals old bit.

Remaining forward glue: complete root span fields, onehot combined rows, and binary child splits including actual boundary replacements. No extra source assumptions are to be hidden in final pumping reversal.
