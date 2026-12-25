# Paper I — Cycle 1046: exact modulo C_t and literal terminal decision sentences

Frozen modules:
- `PaperIPrefixGeneric.lean` SHA-256 `fa89fdaf857ebdcea8d4412bcd98db5af36647d00613f731c1ccb4d213ca39f9`; 16 named theorems.
- `PaperIActualDecisionSyntax.lean` SHA-256 `b66e772fbbb889ced83d490f48653fd676f1832703e40ac305908af1ead8a615`; 21 named theorems.

Both exact preprint modules compiled exit 0 with pinned Lean 4.26.0 and
Mathlib. No new project-specific assumptions or placeholders. The final
per-theorem audit files are `PAPER_I_PREFIX_GENERIC_AXIOMS.txt` and
`PAPER_I_ACTUAL_DECISION_SYNTAX_AXIOMS.txt`. Cumulative Paper I 987
before dependent hull additions. Independent audit requested.

## Actual fixed modulo compiler

`MarkerForcingI`, `represented_formula_slotsI`,
`formula_global_raw_reverseI`, `fixed_formula_raw_bridgeI` generalize the
actual same-word raw SAT equivalence to arbitrary supplied marked-output
bounded formulas with exact marker extraction. `mod_marker_forcingI`
and `mod_noSE` establish that property for the actual `modFormula q`
by its literal first two conjuncts. The bound W=(t+1)q+1 and common
majorant S=2+t+W+|X| give the fixed common polynomial layout; no native
scanner or supplied prefix tableau is used. `modFormula_Holds_MOD_I`
proves exact string-variable substitution and length agreement with
the existing two-sorted MOD sentence. `mod_prefix_raw_compilerI`
constructs represented marked table and raw word by bare V0 comprehension;
its actual raw verifier SAT is equivalent to Holds MOD in arbitrary
V0 models. `modCommonCompiler`, `std_mod_emitted_word_exactI`,
`std_mod_common_literal_exactI` identify the same standard word C_t
and prove pointwise agreement with the original executable RawParser.
`std_modCommonCompiler_sat` gives standard satisfiability for every
positive fixed q and ordinary t, with actual marked input.

## Whole literal decision sentences

`rawValidCNFFormula` is actual bounded raw marked grammar, not SAT.
`rawValidCNFFormula_semI`, `emitted_raw_validI` prove every represented
compiler word valid. `RawSatI` and `rawSatFull` use the actual
two-string old-language verifier, with all numeric parameters eliminated.
`validDecCodeFull` uses actual complete static rank/code syntax.
`terminalFull` uses actual firstRecord/YES or NO with positive time,
genuine live earlier states and actual decision trace checker;
`terminalI_verdictI` identifies the exact previously proved ambient
first-terminal verdict predicate.

`UDecFormula`, `UDecFormula_semI` literally express the manuscript's
clock-free UDec (valid raw CNF guard, terminal true iff internal SAT).
`TDecFormula`, `TDecFormula_semI` literally express clock-certified
TD with ordinary model-number degree, marked input guard, and actual
capped recurrence clockFormula base n+2. `TDec_implies_UDec_holds`
is checked pure logic. Both full literal ASTs are closed
(`UDecFormula_closed`, `TDecFormula_closed`).
`UDec_refute_familyI` and `TDec_refute_familyI` expose the exact
terminal-family nonexistence hypothesis for the concrete guarded-advice
hull construction; no abstract SAT predicate is used.

The separate source-agent hull compiler/termination theorem supplies the
actual family obstruction. The generic wrappers above alone do not
instantiate its seed or establish the full independence theorem.
Unconditional standard truth of clock-free UDec (actual finite exhaustive
native algorithm) is a separate proof obligation for two-sided independence.
