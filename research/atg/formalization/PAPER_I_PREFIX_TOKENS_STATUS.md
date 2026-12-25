# Paper I Cycle1041 — actual raw native token/physical clause bridge in V0

Frozen `PaperIPrefixTokens.lean`, SHA-256
`53250599d7588017db5f5abfa8e1b0776404b63d6febba4f8469ce64f7c066db`.
70 new named theorem proofs and 70 complete axiom audit lines in
`PAPER_I_PREFIX_TOKENS_AXIOMS.txt`. Pinned Lean 4.26.0, no warnings,
errors, sorryAx or custom axioms. Paper I cumulative 787.
Dependency: Cycle1040 PaperIPrefixAssignment and prior verified V0
arithmetic modules.

## Verified model-relative results

- `litAt_semI`, `prefixRel_semI`, `segAt_semI`, `recordAt_semI`,
  `rowToken_semI`, `fullToken_semI`, `emitBit_semI`,
  `emit_native_semI` establish exact model semantics of the actual
  literal native emitter, including fixed 11-token false units, sign,
  unary strokes, terminator, clauses, arithmetic progression tail,
  false padding, eight descriptor fields, physical 3-bit token code
  and final marker. `represented_raw_tokens` proves actual marked raw
  bit word exists in every V0 model by literal bounded comprehension,
  with exact physical length and semantics for every position below it.
- `triValue_add`/succ and `prefValue_add`/succ/strict, and
  `prefix_coverI` establish exact progression intervals. Coverage of
  **nonstandard** offsets by a unique literal index uses actual bounded
  comprehension and the maximum present prefix index; it is not a
  standard summation or externally chosen sequence. `litAt_insideI`,
  total, unique and `segAt_insideI`, total, unique prove exact
  physical token regions. `record_layout_exact`, `recordBlockOK`:
  every coordinate of each canonical padded record admits a unique
  token, and no outside coordinate admits one. Capacity and polarity
  premises are explicit.
- `RawLiteralI` recognizes actual sign, every intervening unary
  name stroke, and terminator at the corresponding actual offset.
  `rawLiteral_name_unique` excludes spurious longer/shorter names
  by a physical stroke/terminator clash; `seg_sign_invI` identifies
  literal signs. `record_rawHit_exactI` proves exact raw literal-hit
  acceptance of a canonical emitted clause iff the model's actual
  semantic signed clause is satisfied, with false padding ignored
  given both reserved assignment values false.
- `unitBlockOKI`, `fullToken_at_rowI`, `fullToken_totalI`,
  `fullToken_uniqueI`: nonstandard token rectangle addressing,
  coverage and uniqueness, conditional on each descriptor row's
  token region being well formed. `emitted_rawCodeI`,
  `rawCode_uniqueI`, `fullToken_from_bitsI`,
  `rowToken_from_raw_bitsI`: bidirectional exact decoding of the
  three actual emitted raw bits, not a substitute symbolic token
  encoding. The finite token code is explicitly constrained to 0..5.
- `physical_raw_clause_satI`: the actual emitted physical row's
  raw-code/sign/stroke/terminator literal-hit verifier under the
  represented assignment bit function is equivalent to semantic
  signed clause SAT. Requires explicit row descriptor correspondence
  and verified row token coverage, adequate record capacity and
  false reserved names. This connects actual physical raw bits to
  the clause semantics from Cycle1040.

## Remaining exact obligations

Uniform common polynomial B/L/D and actual native MWell adequacy in
arbitrary V0, plus every acquired physical descriptor row's one-hot
well-formedness and its correspondence theorem hrow. Thus the new
physical-clause equivalence is conditional on a populated correct
descriptor row, not yet an unconditional entire native constructor.
Global raw verifier must combine the exact row token/block semantics,
grammar adjacency, clause boundaries, order, reserved initial two units,
and greatest unary literal index/exact assignment width. The original
reverse trace projection must ensure its marker bit agrees with the
SAT witness. These are not claimed proven. No complete bare V0 native
SAT/trace equivalence or headline independence theorem is asserted.
