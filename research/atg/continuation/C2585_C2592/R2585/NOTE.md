# R2585 — actual decoded EF arena and proof-line soundness in arbitrary PA

## Exact result

In every model A of the literal historical PA theory, take the given beta-coded tables for the actual D2538/R2545 proof arena, a sequence of extension gates, and proof-line node indices. Counts may be nonstandard elements of A. Normalize child references to succ(raw child ID) and place a zero dummy in slot 0; unused references are zero. The input conditions are acyclic arena references, topologically ordered extension gates with Boolean signs, an initial Boolean assignment, precisely matched proof-line syntax (below), and a valid terminal line matched to the negation of the supplied formula root.

**Then there exists a beta-coded extension of the initial assignment and a beta-coded valuation of the *whole* arena, with every checked proof line true and the supplied formula root false.** This is the theorem `decoded_terminal_false`, using literal PA induction, actual PA beta extension and the actual 31 schemata of R2545. It is not external induction over the nonstandard indices, and does not assume a generic proof-soundness axiom.

## Construction and proof

1. `ArenaVal2585.lean`: four beta-coded descriptor tables contain opcode, normalized left and right references, and variable index. The formula `nodeD` binds eight values and computes the actual eight-opcode truth function, including negation, or, and, implication and iff. `ArenaOK` requires every operand address at most the current internal raw index. Thus an actual beta append yields the new slot, and all earlier row truths are preserved. `arenaPrefix` is a literal DFormula with bound guard and definite row equations. Actual PA induction proves `arena_valuation_completion`; a second explicit literal equality-prefix induction proves uniqueness of every entry through K. Values are Boolean on every genuine node; the dummy is zero. Distinct standard numerals in arbitrary PA establish the exact native opcode semantics.
2. `ArenaPat2585.lean`: `PatMatch` follows the actual EFNative2545.Pat syntax, binding metavariables to internal arena indices, and requiring matching opcodes and normalized child references for each standard finite pattern. Induction on this finite pattern proves equality of the actual internal node truth and the Boolean value of the actual pattern. Applying *unchanged* `EFNative2545.rules_sound` (all 31 rules) gives actual internal rule soundness at any matched indices.
3. `ArenaProof2585.lean`: `SignedMatch` recognizes a genuine signed literal by actual var index or negative var node. Together with R2577's theorem, every matched extension line is true. Each inference row specifies actual matched premises at strictly earlier line numbers; each extension row specifies a literal extension gate record from the completed valuation. The explicit arithmetic formula `linePrefixD` requires all earlier lines to have evaluation 1, using beta for both the line-index table and the arena valuation. Literal PA induction, discharging the local inference and extension steps using the concrete checked rules, proves `actual_paid_line_truth` at all internal line numbers, not just the standard cut. Finally `decoded_terminal_false` constructs both valuations and derives falsehood of the supplied root from its matched negated terminal.

## Limits

The packed code to *model-internal decoded tables* transport is still required: the prior Lean external byte parser and its historical Val bridge cannot by themselves imply that an arbitrary nonstandard accepted proof has these tables/relations in an arbitrary PA model. In particular, the actual model parser must deliver all `NativeRuleRow` or `NativeExtensionRow` matches, every frame/root/line binding and the genuine raw-CNF root semantics. The theorem works on the exact decoded syntax semantics with beta table inputs, not directly on universally quantified accepted historical proof codes, so it does **not** close full object PA EF soundness yet. Nor are beta codes shown polynomially bounded, so no PV₁/S₂¹ lifting or Oliveira 5.15 conclusion follows. No independence or unrestricted receipt production claim.

## Reproduction and controls

Pinned Lean 4.26.0, recovered archive, restored Mathlib and source-local L2517/L2525 replay required (see L2573 replay-prior.sh). Run replay.sh, which independently compiles R2577, actual EFNative2545 and the three new modules under a fresh temporary olean directory. Logs contain no sorryAx. Ordinary executable control reproduces actual original native proof arenas, normalizes addresses, evaluates every row by both the arithmetic opcode formula and independent Boolean evaluation, completes signed extension assignments, and checks each stored proof line true and terminal root negation; the tiny schedule is additionally beta-coded via actual CRT. This does not prove the missing model decoder transport.

PASS: tiny proof, 70 actual arena nodes, 73 lines, one extension, 2,560 checks; full stored affine proof, 132,706 nodes, 206,513 lines, 340 extensions, 1,887,704 checks. Total 1,890,264.


New Lean theorem declarations: 24; 17 audit directives, all ordinary axioms only.
