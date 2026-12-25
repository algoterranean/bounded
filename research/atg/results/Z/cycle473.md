# Z473 — exact read-conflict pins and complete bounded refinement tree

**Status: Lean-checked finite read consistency and conditional
completeness of R462's pin-only search.** No assertion of native
graph correctness, existence of a small pinset, small-rank fixed-D
output support, or ordinary bounded-arithmetic proof is made.

In `proofs/ConflictPinSearch.lean` a read record is a finite list of
(position, bit) pairs. A position is a conflict exactly when both
bits appear among its recorded visits. A specific record is retained
by a pinset iff none of its pinned positions has such a conflict.

- `pinned_assignment_iff` proves this exact test is equivalent to
  existence of one bit assignment on the pinned positions matching
  every recorded read of each such position. The proof constructs
  the assignment from presence of a true read; it does not impose
  consistency at forgotten unpinned coordinates.
- `accepted_monotone` proves retention under a larger pinset implies
  retention under any smaller one. A coherent path therefore persists
  under every pinset. The actual conflict list is computed by filtering
  the recorded positions and its membership is proved exact.
- `pivots_fresh` proves every conflict candidate from a currently
  retained sample lies outside the already pinned positions.
  `disappearing_path` proves that if such a sample ceases to be
  retained under a larger target, a new position in the target is an
  actual conflict of that particular sample. Conversely adding a
  conflicting position eliminates that record. This does not assert
  the same output cannot be supplied by a different path.

The search theorem permits a full supplied path record type (P)
with separate read projection and output-vector map. In particular,
two genuine/conservative graph paths with identical read sequences
but different other replay data need not be identified. The explicit
`Oracle` interface abstracts only these checked R462 conditions:
1. Every sample at a bad rank node is an actually retained graph path.
2. For a pin extension of that node, if the sample's exact read
   consistency survives, its original output vector remains in
   the target source hull. This preserves all non-pin graph guards
   from the actual sample path.
3. If all sampled output vectors survive in any target hull, that
   target is not small (e.g. the actual independent-vector rank
   obstruction).

The rank obstruction itself is a hypothesis about checked graph data,
not assumed successful pivot discovery. Under it,
`target_has_pivot` proves a fresh actual conflict from one of the
selected sample paths belongs to any successful target extension.
If no sample conflict could disappear, all sampled outputs would
remain, contradicting the target's small-hull property.

`bounded_search_complete` inducts on the remaining pin budget.
At a good node it returns that node; otherwise it follows a fresh
conflict contained in the successful target and preserves
duplicate-free pinsets and subset containment in that target.
At depth zero a bad node is impossible: the fresh pivot would
increase the current distinct pin count over the target budget.
The finite pigeonhole reduction uses Z361's actual list-subset
cardinality lemma. `root_complete` specializes to empty initial pins.

The concrete tree enumerator branches on every actual sampled
conflict. `uniquePivots` instead filters a fixed complete
duplicate-free position enumeration, so it preserves all candidates
while charging at most one branch per position.
`finite_root_complete` proves the deduplicated tree still complete.
For (B) positions, `uniqueNodes_count` gives the exact geometric
node-budget recurrence (T(0)=1, T(d+1)=1+B T(d)) as an upper
bound for the unpruned enumerator; stopping at a good node only
reduces work. This formalizes the finite tree bound but not the
individual source-hull query cost or the (3^r) pin value state
factor in R462.

Thus exhaustive prebudgeted conflict refinement is complete for
the specified abstraction, provided every node supplies the asserted
retention and rank checks. It does not prove those checks from an
arbitrary native replay automaton, that the target exists, that the
computed hull is small, or that every original D reply has a particular
source classification. Conservative paths retain their status; a
spurious conflict record is not a genuine native input history.

Checked Lean 4.26.0 / Std with Z361:
```sh
mkdir -p /tmp/atg-lean473
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean473/EncodingCount.olean research/atg/proofs/EncodingCount.lean
LEAN_PATH=/tmp/atg-lean473 "$L" research/atg/proofs/ConflictPinSearch.lean
```
Exit 0. `pinned_assignment_iff` uses `[propext]`;
`uniqueNodes_count` uses `[propext, Quot.sound]`;
`target_has_pivot`, `root_complete`, and `finite_root_complete`
use `[propext, Classical.choice, Quot.sound]`.
No sorry or custom axioms.
