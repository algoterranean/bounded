# L3261 — literal PA least terminal, arbitrary native code, physical crop and clock

Continuation of L3253, using the original Paper I decision syntax. All parameters
are elements of an arbitrary literal PA model, not external standard bounds.
There is no new axiom, no assumed simulation closure, no alteration to the
historical grammar or checker.

* `CropGrid3261`: from arbitrary static legal dimensions and original represented
  code, build a marked word at a different horizon Z. The rank area is copied
  bit by bit, control offsets remain, and each work head/cell field is physically
  reindexed from old stride T+1 to new stride Z+1. The new marker and length
  follow from actual PA markedRowGrid. Original staticFormula survives, by
  StaticKeep3253 (not a semantic substitute).
* `CropShape3261`: transfer original one-hot shape, trit values, nonterminal
  flags, and complete zero-row initialization. Head positions bounded by the
  row number ensure the shortened area contains the true old head.
* `CropStep3261`: transfer the complete original dynStep at every retained LIVE
  source row. The genuine rank lookup, code action, input update, work read,
  work write and frame bits all survive; no assumed external computation.
* `CropRecord3261`: given the first terminal index Z>0 in an original full
  history, construct a new physically marked history satisfying the exact
  historical firstRecord(v), including static, body, liveFlags and final flag.
* `LeastFlag3261`: literal two-sorted bounded no-earlier-terminal formula compiled
  through actual checkerGraph to an arithmetic DFormula. Object PA induction
  proves either every row through T is live or a least terminal index exists.
  No external induction over nonstandard indices.
* `TerminalChoice3261`: original initializer plus static legal q>0 proves row
  zero live; the selected least terminal is therefore positive. The exact
  earlier-live and final-flag assertions feed CropRecord3261, yielding actual
  firstRecord of either sign, or all rows live at the entire supplied horizon.

The distinction between exhibited timeout history and exclusion of all
competing histories is important. A timeout here is a full witness with all
rows live; ruling out an alternative earlier terminal witness requires native
arbitrary-model determinism across copies (future work). Likewise, signed
firstRecord existence does not imply the code computes SAT correctly.
Therefore nothing here proves PA's global conventional D sentence, its
negation, independence, or any additional complexity separation.

* `ClockChoice3261.clippedClock3261`: exact original firstRecord at elapsed t,
  and internal PowGraph base n+2 exponent d with t≤T, imply actual original
  NumericTerminal(v,e,F,d) through actual_terminal_iff_power and
  numeric_terminal_exact. The original clock certificate is constructed by
  that checked bridge, not assumed.
* `ClockChoice3261.actualClockChoice3261`: combines actual arbitrary-code
  L3253 PA induction, least-boundary selection, physical horizon crop and
  clipped clock. For ANY internal input length n, valid static code/rank e,R
  and internal d, obtains T=(n+2)^d and one full original marked trace W.
  Either every row through T is live, or there are internal t≤T, sign v and
  physically cropped Z satisfying original firstRecord(v), exact agreement
  with W, and original NumericTerminal(v,e,F,d). Includes d=0; no requirement
  of exterior fixed degree. This completes existence of the physical
  variable-bound run and extraction of literal signed terminal results,
  not deterministic exclusivity across histories.

## Reproduction

Pinned Lean 4.26.0, historical archive and checked L-role dependencies as
in replay.sh. Execute
`bash replay.sh CropGrid3261 CropShape3261 CropStep3261 LeastFlag3261 CropRecord3261 TerminalChoice3261 ClockChoice3261`.
Seven modules, 19 principal axiom outputs, all only ordinary Lean axioms,
zero sorryAx. This is the Lean formalization of all-PA-model semantics,
not a global PA proof of any SAT algorithm's correctness. In next cycle,
formalize same-input deterministic uniqueness across arbitrary internal
native code histories, then establish timeout iff no original terminal
certificate at the given degree, and connect actual PA_TDec to the
uniform signed simulation.
