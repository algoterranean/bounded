# Z497 — exact sorted-adjacent congruence checking (Lean)

**Status: finite sorting, adjacent-check equivalence and original
collision witness verified in Lean.** This supports L492's alternative
congruence factorization, not a proof of bounded comparator-network
width, actual all-stage satisfiability or PV₁ nonproof.

`proofs/SortedCongruence.lean` operates on arbitrary finite record
lists with an explicit natural-number key and arbitrary payload.
The records themselves, including their original symbol, ordered
argument tuple and provenance, are transported as whole objects.

- `insertBy` and `sortBy` implement a concrete comparison-based
  insertion sort. `sort_perm` derives a true `List.Perm` of
  whole input records without any sorting or permutation axiom.
  `sort_sorted` proves pairwise nondecreasing keys. Every projected
  field, including original provenance, is correspondingly permuted
  (`sort_preserves_projection`); this does not discard duplicates,
  overwrite payloads, or compare keys detached from their records.
- `adjacentAgree` checks only neighboring equal-key records.
  The `head_agrees` theorem proves that for a sorted list, a later
  record with the head's key forces all intervening keys to coincide
  by order monotonicity, hence its payload agrees through the
  consecutive checks. Induction gives `adjacent_to_all`:
  adjacent equal-key agreement implies every equal-key pair agrees.
  The reverse implication is immediate but also proved.
- `sort_adjacent_iff` combines sortedness, this propagation, and the
  exact permutation to prove that checking adjacent equal keys in
  the sorted list is equivalent to checking **all** same-key pairs
  in the original unsorted records. `adjacentCheck` is an actual
  Boolean checker and is proved equivalent to the logical condition.
  No distinctness, stable order of ties, or payload ordering is
  assumed.
- A specialized application `Record` contains its symbol, full
  ordered argument class tuple, payload (result class or relation
  truth), and origin. `finite_congruence_check` proves exact
  equivalence to original function/relational congruence under
  the explicit faithful encoding condition:
  [
  \operatorname{key}(a)=\operatorname{key}(b)
  \iff a.\mathrm{symbol}=b.\mathrm{symbol}
        \ \,\land\, a.\mathrm{args}=b.\mathrm{args}.
  ]
  This condition must be checked/proved by the real finite key
  serialization. In particular lossy hashes are not silently
  permitted. Different result classes on a shared key produce
  a genuine failed equality-congruence check.
- `badAdjacent` is a finite first-conflict scanner returning the
  actual adjacent pair, not only a Boolean failure. The theorem
  `failed_sort_witness` derives from a failed sorted Boolean
  check an actual pair of original records with the same symbol
  and full ordered argument tuple, but unequal payload. Both
  original memberships and provenance are preserved through the
  concrete permutation. Duplicates and separate original
  application names are allowed.

This verifies the logical exactness of the adjacent-check
replacement and a concrete sort implementation, not a particular
logarithmic-depth comparator network, bit-level faithful-key
encoding, circuit CNF encoding, or graph-width estimate. Adjacent
checks become linear in sorted record count, but sorting itself
must be charged: the insertion sort here has no claimed low-width
or small-depth circuit realization. The genuine finite stage must
include every actual application/congruence record, class equality
choice and original PV ground axiom clause; the theorem does not
produce compatible valuations for those clauses or bypass the
actual bad-clock constraints. No all-stage existence or proof-size
lower bound follows.

Checked Lean 4.26.0 / Std, standalone:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/SortedCongruence.lean`.
Exit 0. `sort_perm` has no axioms; `sort_sorted`,
`sort_check_iff`, and `finite_congruence_check` report
`[propext, Quot.sound]`; `failed_sort_witness` reports
`[propext]`. No sorry/custom axioms. Unused simp linter warnings only.
