# Z585 — exact finite laminar binary-prefix allocation

**Claim:** For a fixed width n, consider an arbitrary finite list of requested binary prefixes, allowing identical requests to repeat, sorted by nondecreasing prefix length. Each needs a distinct n-bit completion. Necessary and sufficient is that each request u has strictly more completion slots than the number of later requests whose slot sets intersect its own slot set. This is an exact local Hall-type criterion for this nested/disjoint family.

**Lean artifact:** `proofs/PrefixCapacity.lean`, standalone Std.

- `words n` actually enumerates all n-bit words; checked membership iff length n, no duplicates and length 2^n.
- `slots n u` actually maps the words of length n−|u| to their u-prefixed words; empty if |u|>n. `slots_mem`, `slots_length`, `slots_nodup` verify precisely the slot semantics and count 2^(n−|u|) for |u|≤n.
- `compare_prefix`: two prefixes of the same word are comparable. `laminar_slots`: when |u|≤|v|, the v-slot set is either contained in the u-slot set or disjoint.
- `Assigned` records an actual chosen slot per request in matching list order. `overlap` tests actual intersection; `demand` filters later requests with an intersecting slot set. `assigned_count`: among any already assigned later requests with prefixes of at least the current length, the exact number of selected values in the current prefix's slot set equals the demand count. This counts repetitions of requests, not just distinct prefix labels.
- `assign_distinct`: inductively allocate tail first, and use actual nodup slot cardinality to find an available value for the current request. No assignment is assumed. `capacities_necessary`: any nodup assignment contains the current slot and all later selections counted by demand, so strict capacity is mandatory. `ordered_capacity_iff` combines both directions. No general Hall theorem is used as a black box.

For exact-length positive integers of common bit length ell≥1, write the ell−1 lower bits in least-significant-first order with an implicit high 1. Fixed low-bit suffixes become prefixes in this representation; the finite combinatorics applies to those root candidate sets before any further restrictions. This reading is separate from a formal standard Nat realization theorem. The checked criterion is for assigning distinct fixed-width *words* at the prescribed width, arranged in broad-to-narrow order; requiring more than prefix/width (other term collisions between components, actual absolute high-bit/arithmetical constraints, or arbitrary PV functions/clock clauses) may shrink or break the laminar sets. No full-stage satisfiability or complexity theorem; the explicit slot lists can be exponential in width even though symbolic prefix counts may be simple.

Verification:
```sh
pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/PrefixCapacity.lean
```
Exit 0. `#print axioms` reports [propext] for slots_length, and [propext, Classical.choice, Quot.sound] for laminar_slots, assigned_count, assign_distinct and ordered_capacity_iff. No sorry or custom axioms.
