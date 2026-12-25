# Paper I Cycle1040 — represented native gate assignment and internal descriptor assembly

Frozen `PaperIPrefixAssignment.lean`, SHA-256
`484abf8b2c747c270b48045b01ad107173cd64b3909d13689dcd96df4cbfa588`.
58 new named theorem proofs; all 58 clean axiom declarations in
`PAPER_I_PREFIX_ASSIGNMENT_AXIOMS.txt`. Pinned Lean 4.26.0, no warnings,
errors, sorryAx or custom axioms. Paper I cumulative 717. Dependency:
Cycle1039 PaperIPrefixInternal and its existing PaperIIICNBare arithmetic.

## Verified substantive milestones in arbitrary V0 models

- `valueAt` is actual old bounded language, with subtree root truth
  expressed by capture-avoiding substitution of the original native
  formula. `valueAt_exact` proves its exact model semantics, including
  nonstandard bounded quantifiers, disjoint address/child routing and
  subformula truth. `valAt_interval`, `valAt_param_root`,
  `valAt_branch_child` and `valueAgreement_check` verify root and child
  truth and all local gate equations, not assumptions about external
  assignment existence.
- `represented_values_exist` constructs the complete marked gate value
  word by literal V0 bounded comprehension, with specified physical
  length, exact input-bit agreement and all model gate-region value
  queries. `represented_native_gate_assignment` specializes to actual
  native trace formulas. Each is conditional on the explicit sufficient
  model-relative fanout/layout condition MWell.
- `shifted_assignment_exists` constructs the actual shifted marked word
  (false reserved variables 0,1, shift +2, exact final marker). 
  `slotsI_gate_equivalence` is a bidirectional arbitrary-model
  equivalence of all actual shifted signed clause slots and local
  copy/NOT/AND/OR/constant equations, even with nonstandard fan-in.
  `slotsCheck_iff` lifts to all acquired nodes.
  `represented_native_slots_assignment` combines these to obtain an
  actual represented assignment word obeying all model-relative signed
  clause slots, exact assignment width, false variables, input agreement,
  and root truth iff the original literal native trace-check formula.
  A true supplied native trace therefore gives correct local clause
  values in arbitrary V0 models without a separate arbitrary-depth
  circuit-evaluation assumption.
- `slotField_semI`, `hasGate_semI`, `nodeField_semI` verify the actual
  slot, gate and active/idle row field formulas in arbitrary V0 models.
  `nodeField_total_uniqueI` proves the active or idle clause descriptor
  field value exists and is unique if the explicit record capacity
  condition holds.
- `rowField_semI`, `tableBit_semI`, `tableCoordinate_fieldI`,
  `nativeTable_model_sem`: arbitrary-model exact semantics of the
  full actual native descriptor table acquisition formula, including
  regular slot rows and root/highest-name rows, marker, and unique
  physical coordinate addresses for the model rectangle. This is
  the formula/coordinate bridge that complements the original
  native_table_v0_exists comprehension from Cycle1037. The explicit
  final theorem combining those two under one output-string statement
  was not frozen this round.

## Remaining exact obligations

The actual model raw token emitter and raw parser verifier must still
be connected to these complete model-relative gate/descriptor semantics
(no raw-verifier implication is assumed or claimed here). In particular
prove each model-relative descriptor row is well formed under uniform
explicit polynomial L,D and common B (including the native MWell
condition); finish model row-level field totality and capacity proof;
verify exact raw token grammar/literal locations and assignment width
and every literal/row's SAT semantics. The reverse projection from a
satisfying raw assignment needs marker agreement with the original trace
formula; the represented forward extension is now proven at the
literal signed-clause level. No complete bare V0 raw SAT/trace
equivalence or headline independence proof is claimed.
