# Z489 — exact strong gluing of partial congruence tables and named formulas

**Status: Lean-checked finite algebraic gluing and local constraint
preservation for L476/PI203.** This is a scoped logical certificate
theorem, not an all-stage satisfiability construction for the actual
padded bad type or a proof of PV₁ nonproof.

In `proofs/CongruenceGluing.lean` represent the supplied relabeling
of two local quotient-class domains by
[
D_L=S\sqcup L,\quad D_R=S\sqcup R,\quad
D=S\sqcup(L\sqcup R).
]
Here (S) is the already checked common named interface of value
classes, and (L,R) are disjoint private local classes. The initial
local term partition/congruence closure and its named-interface
relabeling are hypotheses at this level, not computed from arbitrary
ground equations.

- `inLeft_injective`, `inRight_injective` prove both class
  embeddings injective. `cross_eq` proves any equality of
  transported values across sides arises at exactly the same shared
  class. `cross_args` extends this to arbitrary finite argument
  tuples, including the empty tuple for constants.
- Actual partial function entries contain a symbol, argument list and
  value; relation entries contain a predicate symbol, argument list
  and Boolean truth. Within-side consistency is preserved by the
  injective embedding. The merged tables are explicitly the
  concatenation of the transported local table entries.
- `glueOps_consistent` proves the merged partial functions are
  well-defined, provided repeated same-symbol shared-input
  applications agree on a *shared* result class. The only competing
  cross-side entries can occur on identical shared argument tuples,
  as derived by `cross_args`. Similarly `glueRels_consistent`
  proves consistent predicate tables when shared-input truth agrees.
  `glueOps_requires_compatibility` proves the strong shared-output
  condition is also necessary for this particular strong gluing.
  A weaker amalgam identifying extra private classes is not ruled out.
- `opLookup_record` and `relLookup_record` implement and verify
  arbitrary total lookup on the merged domain (a chosen fallback
  value for previously unrecorded function tuples and false for
  unrecorded relation tuples). Every recorded entry is retained;
  no axiom is asserted at an unrecorded tuple.
- A supplied named ground application contains the actual function
  symbol, argument names and result name. `app_preserved` checks
  that a transported record is still the correct application
  equation for the embedded named value classes. Ground formulas
  are defined explicitly over equalities, relation atoms and Boolean
  connectives; `formula_preserved` derives exact truth retention by
  structural induction, provided every relation occurrence is
  recorded. Both true and false equality information is preserved
  by injectivity. Whole formulas retain their disjunctions.
- `globalValue` builds **one** global valuation of ground term
  names using the supplied local name lists and the explicit
  shared-name value-agreement check. Under name containment of each
  whole formula/application in its assigned local bag,
  `global_formula_truth` and `global_application_truth` prove
  both local constraints simultaneously hold in the same merged
  named interpretation, rather than merely in separate embeddings.

This directly formalizes the central two-bag strong-gluing lemma.
The actual global syntax check must still ensure every occurring
subterm and application has its supplied name and recorded local
entry, the named-interface classes have been correctly relabeled,
and all shared-input collisions are tested across the accumulated
tables. The tree/running-intersection construction and least
congruence closure on an arbitrary finite ground stage are not
formalized in this file. Local constraint truth must concern the
genuine enumerated PV axiom and PI203 padded-clock clauses; arbitrary
free tables are not substitutes for those checks. Nothing here
establishes the existence of compatible local solutions or useful
separators at every actual stage. Thus it supplies one exact
certificate ingredient of the potential finite consistency proof,
not the consistency conclusion itself.

Checked Lean 4.26.0 / Std, standalone:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/CongruenceGluing.lean`.
Exit 0. `global_application_truth`, `global_formula_truth`,
`glue_formula_truth`, `app_preserved`, `glueOps_consistent`,
`glueRels_consistent`, and `glueOps_requires_compatibility`
report `[propext, Quot.sound]`; `opLookup_record` reports
`[propext]`. No sorry/custom axioms.
