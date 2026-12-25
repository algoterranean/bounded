# Z353 — E316 common-switching progress invariant (Lean)

**Status: checked abstract finite combinatorial lemma; not a bounded arithmetic
formalization of the E316 switching lemma.**

The E316 nonbad common-tree argument has two logically distinct obligations:
(i) maximal families of independent terms give a stage of at most (4rs)
queries that either determines/disqualifies a previously live term or exposes
a new edge of it; (ii) iterating this guarantees a common bound (4r^2s).
We formally verify obligation (ii), with (i) exposed as a hypothesis rather
than hiding it in a complexity or probability oracle.

In `proofs/CommonProgress.lean`, a term is represented by its required edge
list of length at most (r); known edges are a sublist in the term's own
fixed order. A live term (one of a still unresolved child, still consistent)
has a proper known-edge sublist. For surviving terms the known-edge list
grows by inclusion and at least one genuinely new edge. A live term at
stage (i+1) must have been live at stage (i). These are purely local
conditions, not an assumption about the final outcome.

* `length_grows`: inclusion plus a fresh element implies STRICT growth in
  list length, proved from the sublist length/equality lemmas.
* `survivor_rank`: every term live after stage (i) has at least (i)
  known edges, by induction along the actual stage sequence.
* `no_survivors`: no term remains live at stage (r), since its proper
  known-edge sublist would have length at least (r) but its entire term
  has length at most (r).
* `cumulative_budget`: the sum of stage budgets bounds cumulative queries.
* `switching_stage_bound`: the resulting joint resolution and query-cost
  conclusion: every term is resolved by stage r, and cumulative queries are at most 4 r² s.

The theorem tolerates variable per-stage query counts and arbitrary term
collection size, provided the stated hypotheses hold uniformly. In the E316
setting order each term's required edges once, and form known sublists by
restriction; persistent liveness requires the partial restrictions extend
monotonically and resolved children remain resolved. A term that is live but
has no fresh edge after a maximal family query would contradict the required
progress premise; establishing that contradiction from nonbadness is
the remaining E316-specific combinatorial work. Translating term exhaustion
into actual outputs and uniform bounded-arithmetic proofs, as well as the
bad-restriction encoding/count and its complexity bound, remain separate
obligations. This is not a proof of SAT independence, nor a formal derivation
of the E316 random-restriction bound.

Checked with Lean 4.26.0 / Std:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/CommonProgress.lean`.
Exit 0, `#print axioms ATG.CommonProgress.switching_stage_bound` gives
`[propext, Quot.sound]` (no sorry or custom axioms).
