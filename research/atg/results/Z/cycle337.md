# Z337 · Lean-checked two-live-path terminal PMM query adversary

Cycle 337. [E316](../E/cycle316.md), [PI-183](../../proofs/limited_exceptional_gates329.md), [X322](../X/cycle322.md), [P323](../P/cycle323.md). An **actual finite terminal ingredient** of the robust PMM proof, formalized in Lean 4.26.0 with core/Std only: the unqueried-matching contradiction on the layered permutation promise. This does **not** formalize the BIP simultaneous switching/count, the restriction probability/induction, the native table compiler, bounded-number absoluteness, or the independence result.

## Statement and checked proof

The finite model is implemented in [QuerySwitch.lean](../../proofs/QuerySwitch.lean).

Take k matching layers with at least two live labels in every layer. Relabel independently so the chosen source and target both have label 0, and choose label 1 as a second live path. In each layer i<k use either the identity or the 0/1 transposition, chosen by a freely varying bit x(i); every other label is fixed. These are full, legitimate permutations. Each predecessor or successor query on either live label reveals at most the corresponding layer bit. A query on an outside label can be answered by its constant label. The transposition is its own inverse, so both directions obey the same two-path rule. The source reaches target precisely when the accumulated parity of the k bits is zero.

The Lean theorem `noShallowMatchingTree` works with an indexed `MatchTree d`, allowing arbitrary natural-number return labels and both predecessor/successor query flags. Its declared depth d may overestimate actual height. The tree is converted to an ordinary binary `Tree` by replacing an outside-label query by its uniquely selected child and a query on either of the two live labels by a Boolean query on the layer bit, with the appropriate two child selections. `switchRestrictionHeight` establishes height at most d, and `switchRestrictionExact` establishes exact evaluation equality on this switch family by structural induction.

For the ordinary Boolean query tree, `queried` returns the list of layer indices along its **actual adaptive path**. `queriedLength` bounds its length by height. `coveredLength` proves a pigeonhole step without a finite-set library: if all 0,...,k−1 occur in a list, the list has length at least k, by induction on k using erasure of k−1 (remaining earlier indices remain after erasure). Consequently `missingLayer` produces some j<k not queried on the actual all-identity path when height<k. `unqueriedInvariant` proves by structural induction that toggling an unqueried bit leaves the output unchanged, including later adaptive queries (no assumption of a fixed nonadaptive query order). `identityEndpoint` and `singleSwitchEndpoint` establish that the all-identity endpoint is 0, whereas exactly one transposition among the k layers sends source 0 to 1.

The theorem `noShallowEndpointTree` combines these facts to contradict correctness of a tree for the zero-parity endpoint predicate on all inputs. `noShallowMatchingTree` transfers the contradiction to predecessor/successor matching queries through the checked restriction, proving that d<k cannot compute the specified endpoint predicate even on this small subfamily. The input oracle in Lean is Nat→Bool; values at indices outside the k layers are immaterial to the endpoint, and can be fixed to false in both compared assignments. The actual permutation-query model only uses i<k, a submodel of the generous representation here.

The proof supplies a kernel-checked version of the **last combinatorial contradiction** in E316, and applies unchanged after any promise-preserving E316 restriction leaving at least two vertices per layer and a selected live endpoint pair, once the preceding unformalized circuit argument supplies a low-depth query tree. No circuit representation or probability bound is inferred from this finite theorem itself. The original proof needs only two paths and a single unqueried matching swap; the checked parity subfamily is sufficient and avoids any external assertion about circuit separation.

## Verification and integration

Compiled from repository root using pinned Lean 4.26.0:

    ELAN_HOME=/workspace/scratch/b5b7365c2bdb/pnp-tools/elan \
    PATH=/workspace/scratch/b5b7365c2bdb/pnp-tools/elan/bin:$PATH \
      lean proofs/QuerySwitch.lean

Exit 0, no errors/warnings, no `sorry` declarations. The emitted axiom report for the final theorem is:

    'ATGQuerySwitch.noShallowMatchingTree' depends on axioms:
      [propext, Classical.choice, Quot.sound]

These are the standard Lean axioms used in the relevant abstract proofs, not additional assumptions about PMM, circuit lower bounds or independence. The file also prints axiom reports for queried-length, actual-path invariance, list coverage, missing layer, Boolean endpoint and exact restriction lemmas. For loop12 verification, append `QuerySwitch` to the existing list of Lean checks in `verify.py` (do not replace the existing checks). The compiled standalone manuscript remains a paper proof, not a Lean-verified entire theorem.

## Scope toward stronger systems

This terminal adversary is compatible with the unrestricted E316 graph promise and with the sparse modular transcript arguments of E326/PI-183 at their stated scopes. It does not add the needed switching theorem for full unbounded parity/threshold circuits or a proof-witness bridge to V⁰(2), VTC⁰, TV⁰ or PV₁. The challenge remains at the **circuit-to-shallow-tree** or **stronger witness-class** step, not the terminal PMM distinguishing argument.
