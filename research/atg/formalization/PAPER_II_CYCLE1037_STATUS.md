# Paper II, cycle 1037: genuine positive verifier compilation

New module `PaperIILiteralVerifier.lean`, compiled with official pinned
Lean 4.26.0, importing previous verified PaperII and PaperIIDynamicLCC.
The #print axioms audit is `PAPER_II_LITERAL_VERIFIER_AXIOMS.txt`.
No errors, warnings, placeholders, or custom axioms.

**Native verifier contract discharged**. For each raw candidate assignment
`a`, synthesize an actual legal five-tape/972-rows-per-state native decision
table `code a`, independent of the queried formula and the answer. It scans
the native marker-stripped formula payload F, uses literal assignment bits
in its finite control, handles the formula's required virtual final one
at the physical EOF, and rewinds to the genuine left sentinel. It leaves
all five work tapes blank and at origin. Exact physical time is 2|F|+3.
Every input, including malformed formulas, gets its genuine first terminal.

- `scan_prefix`, `parse_eq_scan`: reconstruct the actual consumed raw grammar
  prefix and show the prior defensive exact roundtrip is not an additional
  assumption.
- `tok_sim`, `tokens_scan`, `tokens_verify`: summarize actual parser state by
  clause satisfaction, maximum-width attained flag, capped unary literal
  index and three-bit token phase. These prove exact parser and semantic
  equality on *all* inputs (empty formulas, empty clauses, wrong width,
  overlong variable names, malformed tokens and marker/prefix errors).
- `index_bound`, `decode_index`, `read_bound`: explicit executable
  mixed-radix encoding; 140 states per input assignment width plus constant
  overhead.
- `code_legal`, `actual_row`, `scan_step`, `rewind_step`, `actual_runs`:
  literal native table, exact scanned-symbol row and actual first-terminal
  trajectory, no abstract realization assumptions.
- `positive_compilation` closes the positive subroutine semantics/physical
  readiness component of `DynamicLCC.realizes` literally for raw keys:
  `checkOK (code a) (report a F T) ↔ DynamicLCC.rawV F a = true`.
  The raw code expects F without the mark; rawV appends it exactly as the
  machine's virtual EOF transition. There is no convention mismatch.
- `marked_exact`, `marked_ready`, `marked_ticks`, `marked_states` also
  handle malformed marked certificates through an actual unconditional
  rejecting one-state machine.
- `code_states`, `code_word_size`, `code_word_parse`: exact q =
  140(|a|+1)+3, legal native marked serialization and quadratic bit length
  bound q+2+972q(q+24). This is an explicit assignment-specialized table,
  not a machine containing the query or a precomputed SAT label.
  Constructing rows uses range/map, bounded quotient/remainder,
  and actual literal assignment lookup.

**Remaining manuscript gap:** theorem thm:lcc's negative checker R remains
an arbitrary FP routine requiring actual native realization. Likewise the
generation of actual g_i(x), h_j(x), and fair-list/table production in the
genuine named FP term hull still require the relevant FP closure/standard
native realization and represented clock/history construction. This cycle
eliminates all positive-V semantic and readiness assumptions once its
candidate data are supplied, not the whole LCC compiler or canonical model
theorem. No P≠NP-only conventional independence is claimed. The other
previously documented manuscript obligations stand.
