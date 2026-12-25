# Z401 — capped exponent certificates and frozen-trace truncation (Lean)

**Status: Lean-checked finite capped-clock recurrence, direct quadratic
specialization, and supplied finite trace logic. Not a V⁰ formalization
of the native 36-row machine or a new endpoint independence result.**

For the PI191 robustness repair and candidate Ψ⁺, a cap M≥1 is supplied to the check, avoiding an unconditional existential unary value a^d. In CappedTrace.lean the clock is implemented by the actual recurrence

    u₀=1,  u_(i+1)=min(M,a·u_i).

It is not defined via full powers. A certificate is a finite table of d+1 rows, represented as Fin(d+1) → Fin(M+1), checked at each adjacent pair.

- min_mul_min proves stabilization of the cap under another product, including the zero-base case.
- capPow_exact proves by ordinary natural-number induction that the recurrence equals min(M,a^d); makeCertificate constructs only the bounded recurrence values.
- certificate_rows proves every supplied locally-valid table agrees row-by-row with this recurrence; certificate_exact yields its exact endpoint.
- hot_unique proves that representing each row by its characteristic Boolean bit across M+1 positions gives exactly one marked value. The finite shape has (d+1)(M+1) bits.
- quadratic_local proves directly, using only the first two checked transitions and multiplication, that a d=2 certificate with cap (n+2)(n+2) has that exact endpoint. It does not invoke capPow_exact, general clock totality, or general exponentiation. This is the local calculation needed for Ψ⁺→L⁺.

The trace portion uses a finite chronological supplied table of t+1 complete configurations (Trace), with checked initial row and every local next-configuration update. Its abstract configuration type can include output, state, heads, and tape contents. A success predicate must satisfy the explicit local condition that a successful configuration is completely frozen under the next update.

- truncate restricts the existing finite table to u+1 rows and proves every retained local condition remains valid; no trace is computed from scratch.
- frozen_to proves induction across the supplied suffix, preserving the whole successful configuration.
- success_monotone and failure_truncates derive that a failed trace at t gives a failed trace at every u≤t.
- all_caps_iff_full composes the clocks and traces. At a fixed input and positive base a, a full-clock failing supplied trace through a^d gives a failing supplied trace at every cap, by clipping the existing trace rather than finding new runs. Conversely the all-cap statement gives a full-clock failing trace by taking cap a^d. This last implication is an ordinary standard-natural statement, not a claim that weak arithmetic proves totality of a^d.

The intended weak-base theorem still needs native configuration
serialization and its time-dependent repacking proof: bounded head/tape
and append-output field restriction, the exact frozen-halt convention,
and verification that the old-language formula's supplied bits implement
these finite row conditions using V⁰ comprehension/induction. There is
no proof here of V⁰ exponential totality or of native trace existence
in V⁰. The direct two-step lemma is independent of those demands.
Decision-search conversion and negative-only trace formulations remain
separate proof obligations. This supports the robustness construction,
not the headline PV₁ nonproof.

Verified command:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/CappedTrace.lean`
Lean 4.26.0 / Std, standalone, exit 0. All of `quadratic_local`,
`quadratic_endpoint`, `failure_truncates`, and `all_caps_iff_full`
depend on `[propext, Quot.sound]`. No sorry/custom axioms.
