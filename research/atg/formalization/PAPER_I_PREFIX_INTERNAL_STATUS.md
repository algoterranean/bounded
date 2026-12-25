# Paper I Cycle1039 — model-relative native prefix gate and record arithmetic

Frozen `PaperIPrefixInternal.lean` SHA-256
`fb6b74e8c783b509a90dc38d164ee0f5f8bd3daa7a4ffcee2dc1b2dfdcbcf019`.
66 new Lean theorem proofs, 66 complete axiom lines in
`PAPER_I_PREFIX_INTERNAL_AXIOMS.txt`; no warnings, errors, sorryAx, or
custom axioms. Paper I cumulative 659. Pinned Lean 4.26.0. Dependencies:
Cycle1038 PaperIPrefixAssemble and previously available PaperIIICNBare
division/remainder proofs.

## Actual arbitrary-model theorems

- `expandM_trace` proves the original old-language formula's exact
  truth from its fixed-depth expansion over arbitrary two-sorted V0
  model numbers. Bounded quantifiers may range over nonstandard numbers;
  the unknown input atoms read from the represented trace; out-of-range
  atoms are false by actual V0 length axiom. Both actual native
  formulas covered through native_NoSE.
- `acquire_model_exact`, `acquire_native_model_exact`, `mGateRel_sem`:
  exact recursive gate descriptor semantics of the actual old-language
  acquisition formula in arbitrary V0 models. Numeric unknown trace
  length is supplied without using the trace. Model-relative tags,
  source, fan-in and stride, finite syntax children, and nonstandard
  quantified children are all represented.
- `mspec_interval`, `inside_disjointI`, `mspec_unique`: active gate
  descriptors are unique in arbitrary V0 models conditional on a
  legitimate common fanout/depth MWell. Derived nonstandard interval
  bounds and disjointness from the literal V0 arithmetic theory, no
  standard finite indexing or hidden counting premise.
- `pad_totalI`, `pad_uniqueI`: existence and uniqueness of canonical
  three/four token padding under deficit≥6, using V0 division/remainder
  and rectangle uniqueness. `triangular_totalI`: internal bounded
  induction proves triangular half existence with quadratic bound; no
  standard summation or counting axiom. `prefix_totalI`,
  `prefix_uniqueI`: exact doubled prefix length is total/unique with
  explicit polynomial bound.
- `recordArithmetic_total`, `recordArithmetic_unique` combine prefix and
  padding arithmetic for actual descriptor fields. `mrecordField_sem`,
  `mfield_total_unique`, and `mrecord_formula_total_unique` verify the
  actual recordFieldRel bounded formula in any V0 model, with unique
  value of every legal field index conditional on explicit adequate
  record capacity L. This is a literal formula theorem, not merely
  an abstract semantic length assertion.
- `mgateCheck_sound`, `tree_eval_localI`,
  `gate_root_native_formula`: local acquired gate truth equations
  force root truth iff the actual native trace-check formula holds,
  for arbitrary V0 model numbers and represented trace bits. The
  represented trace projection itself exists via `trace_projection_v0`
  actual bounded comprehension, exact physical length and final marker.

## Remaining explicit obligations

MWell and the explicit sufficient field/record capacity bounds still
need uniform polynomial instantiation from actual native inputs *in*
arbitrary models, not merely standard bounds. The combined row descriptor
and raw token emitter's arbitrary-model physical coordinate semantics
must connect the verified gate and record field components, including
slot selection, idle/final rows and descriptor bounds. Actual **raw
native parser** SAT witness still must imply the local signed gate equations;
gate_root_native_formula proves the latter backward implication but does
not assume or establish parser transfer. A represented assignment
extension from supplied trace to all correct gate values by a literal
bounded comprehension remains open. No headline SAT/trace equivalence
inside V0 or independence claim has yet been mechanized.
