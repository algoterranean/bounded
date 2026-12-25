# Paper I — Cycle 1044: actual raw verifier and complete model-relative bridge

Frozen source `PaperIPrefixVerifier.lean`, SHA-256
`45c372ea99980ffa687353fc806842371a00bd0d941f6ff3617a896b218ecf62`.
48 named theorems, all pinned Lean 4.26.0 compiled exit0 before axiom
prints, cumulative Paper I 915. The per-declaration audit is
`PAPER_I_PREFIX_VERIFIER_AXIOMS.txt`.

## New key proofs
* `rawLiteral_span_codeI`, `clause_delimitersI`,
  `window_length_uniqueI`, `raw_window_canonicalI`: every grammatical
  window in the actual emitter output is exactly one of its two fixed
  reserved false-unit clauses or one of its real physical rows. No
  truncated, overlapping or spurious clause window is accepted.
* `physical_to_global_verifierI`: the actual every-clause verifier holds
  when physical regular rows have a true literal and the reserved bits
  are false and marked assignment width is exact. Maximum literal name
  is exact for all grammatical windows, not merely regular rows.
* `rawTokenFormula`, `rawLiteralFormula`, `partFormula`,
  `clauseFormula`, `grammarFormula`, `widthFormula`,
  `maxWitnessFormula`, `everyClauseSatFormula`, and their semantic
  theorems: literal old-language AST for the raw codeword, unary literal
  spans, complete clause parsing, whole raw word grammar, greatest
  literal name, and evaluation. Explicitly bounded number quantifiers;
  uses checked capture-avoiding substitution in the existing syntax.
* `actualRawVerifierFormula` and `actualRawVerifierFormula_semI`:
  complete literal old-language raw verifier with only two free string
  variables. Exactly equivalent to GlobalRawVerifier. Token count and
  greatest literal name both acquired via bounded existential.
  `actualRawVerifier_scoped` proves 0 free numbers and 2 free strings;
  `actualRawVerifier_noSE` verifies no string equality.
* `mterm_replace_traceI`, `expandM_replace_traceI`:
  actual emitted formula is independent of the unknown trace string.
* `fixed_native_raw_bridgeI` proves same fixed represented raw word
  satisfiable under the literal raw verifier iff some real marked native
  trace of the declared length satisfies the original native bounded
  trace formula. No assumed correct gate evaluator or forced marker.
* `prefix_raw_compilerI`, `native_prefix_raw_compilerI`: complete
  table and raw word obtained by bare V0 comprehension with explicit
  fixed-degree common polynomial majorant. No trace or SAT assumption;
  literal verifier iff native trace existence included in the native
  specialization.
* `native_trace_omission_rawI`: direct transfer of model trace omission
  to the literal raw SAT predicate on that fixed emitted word.

## Remaining
The new old-language verifier has exact raw-token semantics in arbitrary
models and both implications on the actual common-capacity output.
Direct mechanized comparison with the manuscript's executable finite
`RawParser.verify` on arbitrary finite words (and the precise common-cap
compiler word) remains distinct; prior `prefix_cnf_actual` and
`assembled_native_sat` are the separate standard compiler/parser theorems.
One plausible next step is prove the new grammar's finite parser
equivalence for all marked words by sequential scan / clause decomposition,
then transfer standard equivalence to canonical nonstandard models.
The model-relative omission corollary assumes actual trace omission;
the circuit-switching/BIP omission proof and full independence headline
still need formalization. No conventional P versus NP independence claim.
