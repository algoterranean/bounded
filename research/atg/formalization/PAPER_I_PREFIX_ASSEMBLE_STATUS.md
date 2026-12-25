# Paper I Cycle1038 — full standard native descriptor assembly

Frozen `PaperIPrefixAssemble.lean`, SHA-256
`1517dd562124ff24b2e35ed7166ea029c1a221e874798e72bd4c4186bbd02d7b`.
71 clean named theorem proofs and 71 complete axiom declarations in
`PAPER_I_PREFIX_ASSEMBLE_AXIOMS.txt`, pinned Lean 4.26.0, no errors,
warnings, sorryAx, or project-specific assumptions. Paper I cumulative 593.
Dependency: previous Cycle1037 PaperIPrefixAcquire.

## Exact verified progress

- `Stable`, `shift_val`, `eval_ex`, stable_vals_2/3/4: actual de Bruijn
  parameter transport across all nested formula binders, for arbitrary
  two-sorted models independent of arithmetic axioms.
- `recordField_sem`, `slotField_sem`, `gateRel_sem`, `hasGate_sem`,
  `nodeField_sem`, `rowField_sem`, `tableBit_sem`, `nativeTable_sem`:
  complete compositional standard semantic normalization of the *actual*
  Cycle1037 old-language table acquisition syntax. This includes the
  acquisition gate fields, finite tag and slot tests, canonical field
  padding, no-gate idle case, root-true unit and highest-name tautology.
- `spec_unique`: genuine uniqueness of an active gate descriptor, from
  child interval disjointness, exact shape and tag/source/fan-in/stride
  values, and earlier bound proof. `nodeField_selected` and
  `rowField_selected` prove the actual arithmetic rectangle chooses each
  standard clause record uniquely. Standard classical choice is used only
  in reference selectedNode/Table, not in the bounded compiler formula.
- `rowField_physical`, `tableCoordinate_exact`, `nativeTable_physical`:
  exact coordinatewise equivalence for the original nativeTableFormula
  and actual one-hot marked physical table, conditional on sufficient
  common fanout and explicit adequate L for all rows. Includes every
  coordinate, marker and out-of-range false bits, not merely supplied
  table consistency. The actual physical representation is Cycle1036
  tableWire/descriptorCodec. No unidentified alternative CNF encoding.
- `selectedCNF_sat`, `selectedCNF_canonical_sat`: all selected fixed-slot
  clauses plus two false units and final root/highest name clauses satisfy
  exactly the original expansion; active slots cannot be dropped because
  D ≥ W+span and D ≥ B make all queried gate fields fit. Conversely
  dummy padding and inactive slots are satisfied automatically.
- `assembled_native_sat`: standard actual RawParser verifier for encoded
  selected descriptor CNF has a marked satisfying assignment iff the
  actual native packed trace checker has a trace for the legal marked
  machine. Uses sufficient common B and D; arbitrary L suffices for
  *SAT equivalence of the reference CNF* because padding is false; the
  separate physical equivalence demands adequate L for fixed token widths.
  The theorem covers actual native q, input length, horizon, and packed
  trace width via nativePrefixSize.

## Remaining exact obligations

Although the model-independent binding lemmas and prior V0 marked-table
comprehension are verified, the substantive coordinate equivalence and
gate/row uniqueness in this pass are on the standard list model. Internal
V0 arithmetic existence/uniqueness of all acquired fields, exact uniform
polynomial capacity L/D adequacy and descriptorGood for all rows,
composition through the raw emitter, and V0 model-relative internal
SAT/trace equivalence remain. No complete independence headline claimed.
Next target: exploit model-generic binding plus PaperIIIV0MoreArith
rect_unique_general/divmod_total and fixed-depth formula induction to
prove internal gate/descriptor totality, then precise raw-emitter
verification in arbitrary V0 cuts.
