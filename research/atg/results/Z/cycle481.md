# Z481 — exact append-prefix completion coverage and synthetic cube count

**Status: Lean-checked finite old-clock/append semantics and
conservative completion coverage for R470.** No claim of native
dual-guard extraction, arbitrary trace totality, actual continuation
existence, or small source/output chart is made.

`proofs/PrefixCompletion.lean` imports Z401's finite supplied
deterministic trace. The old-machine contract explicitly says that
each actual update appends zero or one new bits to the existing
unread output list (no changes to earlier bits) and every halted
full configuration is frozen. It has genuine live, accept and
reject status observations. Let (H) be the supplied inclusive old
clock, (t\le H) the actual observed prefix stop, (p) its emitted
list of length (ell), (m\le M) the required full assignment
length and padded width.

- `supplied_agree` proves that two separately supplied deterministic
  traces on the same initial full configuration and next-update map
  agree on every row in their common horizon.
- `output_interval` proves from actual local append updates that
  the output at any later row (j) is exactly the earlier output at
  row (i) followed by a list of at most (j-i) additional bits.
  This includes an append on the actual terminal update.
  `halted_prefix_frozen` proves a genuinely halted prefix agrees as
  a full configuration with every later supplied row.
- `completion` defines the conservative envelope exactly.
  A rejecting prefix has no candidates; an accepting prefix has
  one candidate only if its output length is already (m), namely
  that actual output padded by zeroes. A live prefix can admit
  synthetic candidates only if
  [
  t<H,\quad ell\le m,\quad
  \max(1,m-\ell)\le H-t.
  ]
  Its candidates are precisely (pz0^{M-m}) with
  (|z|=m-\ell). The at-least-one-row cost for a still-live
  configuration remains necessary even if it needs no more appends.
- `success_covered` proves that every genuine supplied full-clock
  accepting trace with correct emitted length has its actual padded
  output within that envelope for any separately supplied shorter
  prefix on the same old computation. The proof branches on actual
  status, excludes a rejecting halt via freezing, and derives all
  live conditions from the real supplied update count and append
  interval. It does not assume a successful completion exists.
- `impossible_prefix_no_success` and `live_guard_failure` derive
  a negative assertion against every rival supplied full trace on
  the same old input when the completion set is empty or the live
  guard fails. They do not recover a full positive failing trace.
- `dual_observation_cover` verifies the row coverage of two supplied
  observations (one spatial and one chronological) through their
  later actual stop. `dual_completion_cover` applies the full-trace
  coverage guarantee to that later genuine prefix. No spatial or
  chronological guard predicate is inferred from abstract traces;
  the acquisition must separately provide the two correct prefixes.

The final section constructs an explicit finite list of all synthetic
tail bit strings, with length (2^n), exact membership by length,
and no duplicates. `liveCandidates` prepends the fixed observed
output and appends fixed zero padding. `liveCandidates_nodup`
proves this map injective on tails by list-append cancellation.
Under the checked live guard `liveCandidates_spec` identifies
this exact enumeration with the completion set, and
`liveCandidates_count` gives size (2^{m-\ell}). This is the
conservative unresolved-output cube, not a count of actual old
acceptances or a proof of its affine rank. A genuine early prefix
with a large synthetic tail set cannot be silently treated as a
large family of real final outputs.

The native source assumptions remain explicit: actual deterministic
old full-state updates on the identical complete raw word and
original state, authentic append/halts, actual complete raw grammar
and maximum name (m), original inclusive (Q(n')), genuine stop
observations from R470, and the offline chart/source coverage.
Correct verifier truth is stronger than length/acceptance; the
envelope safely includes every verifier-success if the native
verification implies those two checked conditions. It can also
include nonverifying complete outputs and synthetic tails. No
claim of bounded-arithmetic trace existence or actual D behavior is
made.

Checked Lean 4.26.0 / Std with Z401:
```sh
mkdir -p /tmp/atg-lean481
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean481/CappedTrace.olean research/atg/proofs/CappedTrace.lean
LEAN_PATH=/tmp/atg-lean481 "$L" research/atg/proofs/PrefixCompletion.lean
```
Exit 0. `output_interval`, `success_covered`,
`live_guard_failure`, `dual_completion_cover`, and
`liveCandidates_count` report `[propext, Quot.sound]`;
`liveCandidates_spec` reports `[propext, Classical.choice, Quot.sound]`.
No sorry/custom axioms.
