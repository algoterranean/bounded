# Paper I — Cycle 1045: exact finite standard common compiler and parser

Frozen source `PaperIPrefixStandard.lean`, SHA-256
`73153f7410ed6f39c0963642d1c368c67e3b585345e7584fb01d5648578fbdb1`.
35 named theorems. Pinned Lean 4.26.0 + pinned Mathlib lake environment,
exit 0. Exact 35 declarations audited in `PAPER_I_PREFIX_STANDARD_AXIOMS.txt`;
only ordinary propext, Classical.choice, Quot.sound (or none), no sorryAx or
project-specific axioms. Cumulative Paper I named theorem count 950, independent
audit requested.

## Key new complete finite bridge
* `std_evalI`: exact standard canonical/list-model bounded syntax equivalence;
  respects length and bit access and string equality. The standard model with
  all arbitrary raw bit lists is not falsely asserted to satisfy V0.
* `std_rowField_equivI`, `std_selected_row_commonI`, `std_tableCoord_equivI`:
  actual canonical model acquired fields equal ordinary standard selected
  fields, and common length and field bounds proved from model witnesses.
* `std_table_exactI`, `std_emitted_word_exactI`: actual emitted marked table
  Z and raw word V equal, bit for bit, the standard `tableWire D ds` and
  `encodeCNF (descriptorCNF ds)`, where ds is precisely
  `selectedTable W B d D L (expand X.val Y.val W ν p)`. All descriptors meet
  actual padded grammar and size bounds. No substitution of a different
  equisatisfiable standard compiler word.
* `std_selected_fieldsI`, `std_record_clause_satI`,
  `std_physical_rows_satI`, `std_descriptor_widthI`:
  actual physical row literal truth equals the original decoded standard
  clause interpretation under both false units. Dense width of the complete
  standard CNF is exactly W+span B d+2 ordinary bits.
* `std_global_assignment_widthI`, `std_global_verifier_cnfI`,
  `std_actualRawParser_agreementI`: exact actual bounded verifier iff
  original executable `RawParser.verify V.val (mark a)=true`, for every
  finite marked assignment a, same emitted raw word, not merely existential
  SAT or a new solver formulation.
* `std_native_emitter_parser_traceI`: same original raw parser
  existential SAT iff original supplied `checkPackedTrace` existence,
  for a legally parsed native table and actual fixed prefix geometry.
* `commonNativeCompiler`: explicit uniform common-capacity standard compiler:
  S=majorant, d=formulaDepth, B=S^fanDegree, W=nativePrefixSize,
  U=W+(B+1)^d+B+8, Name=U+2+U², L=5+Name+U*(Name+3)+U³+6,
  D=L+Name+U; actual selected descriptor table and emitted marked word.
  `commonNativeCompiler_exactI` proves original executable raw SAT iff
  original supplied native checker. `commonNativeCompiler_literal_exactI`
  proves direct standard list-model actual two-string bounded verifier iff
  original executable finite RawParser.verify on this precise word, pointwise
  for all marked assignments, without needing legal parse for that comparison.
  This validates the old-language verifier of Cycle 1044 for the actual
  common-capacity compiler, unlike prior separate per-expression compiler.

## Remaining
The standard checker agreement is for the exact emitted common-capacity
compiler and marked assignments (the target grammar). It is not an assertion
of equivalence on every malformed arbitrary raw word unrelated to the compiler.
The compiler definition uses the existing standard selectedTable choice
representation; independent uniform feasible family/acquisition and closure in
the intended omitted-trace model are separate obligations, although the
literal V0 common-capacity model construction is already proved.
The actual BIP/switching omission theorem, full independence theorem, and
conventional P vs NP independence remain distinct unformalized obligations.
