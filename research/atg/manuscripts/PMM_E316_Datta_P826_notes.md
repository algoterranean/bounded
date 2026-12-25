# Proposed Rev806 literature addendum — Datta (23 December 2026)

Separate notes, not an overwrite of the audited manuscript. See [P826](../results/P/cycle826.md).

Suggested addition to the related-work paragraph:

> Concurrent with the development of this manuscript, Datta [Datta26, §§4.1--4.5] gives a strong average-case lower bound for the same full-permutation endpoint predicate against ordinary AC⁰: uniform tuples fixing the specified point versus uniform tuples moving it have acceptance gap N^{-Ω(k)} when k=N^{o(1)} tends to infinity. His proof also handles hosts given by bounded-degree connected patterns, uses matching-preserving restrictions, groups selected terms to amortize formula indices, and distinguishes common and local query trees. The present paper's main theorem concerns simultaneous evaluation for arbitrary subpower-fan-in primitives and the resulting fixed-quadratic supplied SAT-search trace nonprovability, not the first ordinary average-case PMM lower bound.

Proposed reference:

A. Datta. *Public-Key Cryptography in AC⁰ against AC⁰ from Circuit Lower Bounds*. arXiv:2612.38071v1, submitted 23 December 2026, preliminary version. https://arxiv.org/abs/2612.38071

If adding the new P826 average-case local-oracle refinement in a later revision, present it as a Datta/E316 adaptation and include its full group-packing, common/local recurrence, and endpoint coupling proof. Do not simply append it as an unaudited corollary or suggest it applies to full AC⁰[2]. The distinction between earlier project orbitwise verified-witness bounds and Datta's ordinary Boolean gap matters.
