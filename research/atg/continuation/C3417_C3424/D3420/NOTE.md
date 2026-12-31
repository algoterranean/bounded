# D3420 — literal search-record first-terminal clipping

The original historical native formula has two-work .search traces but
the original named firstRecord is .decision-only. FirstSearch3420 defines
the literal .search analogue firstSearchRecord3420 v using the
unchanged historical validNativeTraceFormula.search, positive horizon,
both earlier terminal-state bits false, and actual final native sign
bit. Four checks establish exact semantics in arbitrary genuine PA and
the structured complete prefix from the historical valid trace.

Direct crop geometry:
* CropFormula3420 is a literal PA bit-comprehension rule, protecting
  the rank header and selecting the same retained physical field in the
  old wider grid. In addition to control and two work head/cell lanes,
  it explicitly copies the changed-stride output one-hot length and
  every retained output payload bit. CropWork3420 proves uniqueness of
  each control/head/cell address. CropOut3420 proves separation of work
  and output lanes and exact output-lane address semantics.
* CropGrid3420 uses actual markedRowGrid2965 to construct the new
  numeric history word, with the entire original rank header copied,
  exact smaller history length and genuine high marker, historical
  static search code validity, and SearchCropSame3419 field agreement
  at every retained row. The old horizon and the new horizon are
  arbitrary internal numbers. This is actual arithmetic comprehended
  repacking, not a postulated physical crop function.
* CropStep3420 transfers a real old live step to the clipped grid:
  actual old/new head and output length positions are ≤ elapsed row
  and hence retained; pair trits, actual input, state destination rank
  bits, and actual selected output action are preserved. Before the
  least terminal there is no missing freeze branch, as the two terminal
  flags are false. This applies to genuine old shape/step and exact
  retained field pair.

Both Z3419 cross-horizon field uniqueness and D3412 least-terminal
criterion are previous checked components, not additional complexity
assumptions. Native controls parse 120 actual two-work search codes,
execute both a full padded history and the first positive terminal
horizon, and verify direct crop bit-for-bit equality to the independently
executed shorter trace: 36,413 physical field bits, 2,182 rank header
bits, 120 final markers, 3,455 retained output payload bits. No
asymptotic or arbitrary-model theorem inferred from fixtures.

No claim that a terminal is reached by any particular horizon,
that the compiled wrapper outputs a valid SAT witness, that the
runtime is polynomial or that ordinary P vs NP is independent.

Independent clipping route (verified): FirstViaUnique3420 uses ROOT3415
actual full historical search trace existence at the least terminal
horizon and Z3419 cross-horizon physical determinism, proving that the
new shorter history has the same retained state/input/head/cell/output
length/payload bits as the original. rankHeaderEqual3420 proves equality
of EVERY rank bit using internal PA division and the existing
rankCopies3237, not just selected destination bits. firstSearchClipUnique3420
and searchFirstTraceChoice3420 preserve actual physical marks/length
and rank and establish literal firstSearchRecord3420 at the least
positive terminal. All-live alternative is explicit. The shorter word
comes from actual PA finite history existence, not an arbitrary chosen
record. This is a second path to exact clipping, distinct from
direct crop comprehension and live-step transfer.

Direct final assembly also verified. cropFirstSearchRecord3420 uses only
the actual new arithmetic-comprehended word from searchCropGrid3420,
literal cropped initialization and row shape, and cropSearchStep3420
at every earlier live row. The old real terminal sign and all earlier
nonterminal rows then satisfy firstSearchRecord3420 on that very word.
actualSearchFirstChoice3420 starts from an arbitrary actual full search
trace, returning either all-live through T or this actual direct crop
at a least positive terminal with native sign and all retained fields.
Thus both the direct-comprehension and fresh-smaller-history uniqueness
routes are checked, with exact physical crop semantics.

Verification: all 8 modules and 25 printed principal Lean declarations
clean (0 free), only propext, Classical.choice, Quot.sound, no sorryAx.
Pinned Lean4.26.0. Replay in order from repo root (Z3419 checked objects
must already be available; EXTRA_LEAN_PATH supports its isolated
objects if necessary):
bash research/atg/continuation/C3417_C3424/D3420/replay.sh FirstSearch3420 CropFormula3420 CropWork3420 CropOut3420 CropGrid3420 CropStep3420 FirstViaUnique3420 CropRecord3420
python research/atg/continuation/C3417_C3424/D3420/controls.py
