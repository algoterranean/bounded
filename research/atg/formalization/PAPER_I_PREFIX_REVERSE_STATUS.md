# Paper I — Cycle 1043: reverse raw CNF and actual marked trace

Frozen `PaperIPrefixReverse.lean` SHA-256
`e6d59f88891e5b265964cf91551a481258999d65a8a7973dbb87fd2cd6c0d22c`.
41 named theorem declarations, all pinned Lean 4.26.0 exit 0, exactly 41
per-theorem lines in `PAPER_I_PREFIX_REVERSE_AXIOMS.txt`; ordinary
propext, Classical.choice, Quot.sound only, no sorryAx or project-specific
axioms. Cumulative Paper I count 867 (independent audit requested).

## Actual reverse theorem
* `active_node_fieldI`, `active_row_fieldI`, `root_row_fieldI`,
  `physical_known_recordI`, `physical_rows_imply_slotsI`: every actual
  acquired gate and all its nonstandard slots are recovered from physical
  raw clause matches; root assertion recovered separately. No missing
  gate-sign, model selection, or root assumption.
* `VirtualEval`, `expandM_virtualI`, `native_virtual_markerI`:
  evaluate exactly the actual old-language formula before a trace string exists;
  extract the native terminal-marker requirement from the actual dynamic body.
* `shifted_trace_projectionI`, `native_rows_reverseI`: genuine V0 bounded
  comprehension projection from the original shifted assignment, with
  last physical bit already proved true. Never forces, inserts or alters a bit.
  Returns actual represented trace of declared model-number length satisfying
  the exact original native bounded formula. Both fixed native kinds.

## Exact width and grammar
* `mspec_used_refsI`, `shifted_name_boundI`, `gate_name_capI`,
  `row_name_capI`, `record_literal_namesI`,
  `physical_rows_exact_widthI`: actual name maximum of all regular physical
  rows is precisely suc(W+(B+1)^d); attained by the final width tautology.
  Includes all actual unary names in nonstandard range, not just loose
  polynomial descriptor capacity. Its zero-based maximum yields exactly
  W+(B+1)^d+2 ordinary bits plus marker.
* `ClauseGrammarI`, `record_clause_grammarI`, `physical_rows_grammarI`:
  actual open/close delimiters, every non-delimiter token is inside an
  actual full literal with sign, at least one unary stroke, terminator, and
  a valid within-clause span.
* `GlobalRawCode`, `RawWindowCode`, `GlobalRawGrammar`,
  `global_tokens_blockI`, `row_window_exactI`,
  `unitLocal_grammarI`, `unitLocal_hitI`, `unit_window_localI`,
  `emitted_global_grammarI`: the entire marked physical raw word, including
  both fixed reserved false units, has unique actual token codes and a
  complete clause-window covering grammar. Uses actual model quotient/
  remainder for every record token. Both exact reserved units are satisfiable
  iff their associated variable bit is false.
* `GlobalRawVerifier` is a raw-only semantic specification: marker,
  complete clause-window grammar, actual maximum literal name/marked
  assignment width, and every grammatical window contains a satisfying
  physical literal. No reference to table, machine, or trace. Theorems
  `global_verifier_to_physicalI`, `native_global_raw_reverseI` recover
  both false bits and every actual row hit, then produce the real trace.

## Remaining
The raw-only semantic GlobalRawVerifier is not yet an explicit bounded
old-language AST or verified equivalent to the finite manuscript RawParser;
all-window forward implication from known actual emitted row hits requires
proof that any grammatical window is exactly one emitted clause (no
overlapping, truncated or spurious windows). The width proof is exact for
regular rows; extending it to arbitrary global windows follows that
remaining identification. The word marker and raw assignment width
are not assumed to be enough alone. Full independent theorem, BIP
switching, and general conventional complexity independence remain distinct
unformalized proof obligations.
