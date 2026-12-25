# Z361 — finite decoded-incidence counting (Lean)

**Status: verified finite combinatorial counting lemma.** This supports E316's
encoding argument, but does not claim its graph-encoding hypotheses or its
restriction probability estimate have been formalized.

Let (B) enumerate bad restrictions, (L) enumerate a uniform supply of
distinct completions available to each, (G) enumerate complete graph
encodings, and (U) enumerate admissible advice slots per graph. Assume one
can map a pair (bad restriction, selected completion) to a pair (graph,
advice slot), and a decoder recovers the former pair everywhere on this
map's image; decoding need not be defined away from that image. The theorem
proves the inequality `B L ≤ G U`.
In this formulation neither graph alone nor advice alone need uniquely
identify an incidence. Uniform per-restriction lower multiplicity and
uniform upper advice capacity are the indexing hypotheses, not
pre-assumed cardinal inequalities.

The Lean proof in `proofs/EncodingCount.lean` builds the required counting
theory directly from Std:

1. `length_le_subset` proves a duplicate-free list contained in another
   list cannot be longer, inductively deleting one occurring target and
   proving the remaining members survive deletion.
2. `finRange_nodup` explicitly derives nonrepetition of the enumeration of
   each finite interval, and `pigeonhole` proves the injective interval
   cardinality inequality.
3. `pack` and `unpack` implement actual mixed-radix encoding and decoding;
   inverse laws hold even for empty factors, with no implicit positivity
   assumption on the radix.
4. `incidence_count` composes those inverses and the supplied incidence
   injection to prove the product inequality; `decoded_incidence_count`
   derives injectivity from a partial left decoder.

For E316, the intended next instantiation takes (L) as an integral uniform
lower bound on the number of compatible completions and (U) as an integral
upper bound on usable slots, the latter including child choice, edge
positions, tag information and remaining free path selection. The graph
and advice must permit recovery of each selected incidence, not simply one
representative bad restriction (if a fixed graph can only occur once per
restriction, recovery of the restriction and graph recovers the incidence).
The previously verified survivor decoder may help with this local recovery
obligation; it does not yet prove the full encoding injection. Recovering
the appropriate fractional/factorial incidence estimates, deriving random
restriction probability bounds, and bounded-arithmetic resource control
remain open formal obligations. Z353 is independent and verifies the
common-tree progress/budget part under its local hypotheses.

Verified command:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/EncodingCount.lean`

Lean 4.26.0 / Std, exit 0; `#print axioms
ATG.EncodingCount.decoded_incidence_count` returns
`[propext, Classical.choice, Quot.sound]`. No sorry or custom axioms.
