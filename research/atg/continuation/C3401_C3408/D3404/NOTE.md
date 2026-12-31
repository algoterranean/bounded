# D3404 — actual search-grid successor packing and frozen step

This work uses the original .search dynamic syntax and two-work physical
code, not the .decision five-work row layout. WorkRule3404 specializes
the old literal head/cell rule to precisely two lanes and an extended
common environment including actual output length and output action.
WorkOffsets3404 proves the exact head and cell address inverse semantics:
the destination old head receives the actual two-bit write trit; all
unwritten cells are copied from the specified original row, and head
positions are one-hot from the paid beta table. This is actual DFormula
semantics in every model of literal PA, not a standard array function.

SearchStatic3404 proves preservation of actual historical fullCodeFormula
.search and staticFormula .search from rank-header bit agreement and a
sufficient new marked history length. SearchKeep3404 checks all actual
field-address bounds (states, input, two heads, high/low cell, one-hot
output length, output payload), and SearchSame3404 lifts exact row-offset
bit agreement into all six classes of field agreement, preserving both
physical cell bits separately.

SearchFreeze3404 constructs a new numeric marked word by the literal
patchWholeRow3237/copyRowD3237 comprehension. For a genuine
SearchPrefix3399 ending at internal i<T in a terminal state q≤s≤q+1,
it obtains an actual new word V with exactly the original rank/header
and every other row, packed successor row equal to the old terminal
row, literal valid next row shape, actual static search code validity,
and historical sStep at i (not a hypothetical next-row existence).
It includes full output length and payload in the copied physical row.
This does not itself transport every earlier step/init predicate or
establish the whole searchPrefixAdvance theorem.

Controls independently parse 90 actual small native search code tables
(with all 36 scan-I/O rows per state and differing genuine work writes,
head/input actions, output actions), execute the original machine, and
compare all 19,935 predicted live field bits across 270 real live steps
and exact full-row equality on 270 frozen terminal positions. Actual
selector values and commands are taken from the parsed code row. This
is finite testing of actual layout, not the arbitrary-model proof.

No PA D equivalence, time bound for W_e/O, witness correctness for the
complete wrapper, or ordinary P vs NP independence is claimed.

Next integration: ROOT3407.searchLivePlan3407 now provides actual selected
next state/input and two SearchWorkPlan witnesses and OutMotion. Apply
the checked paid beta-array existence (L3245.betaFive3245 can store the
two required entries with arbitrary defaults in remaining positions)
to the old/new-head and write functions. D3404's packed fields will
then reconstruct actual work-pair trits, one-hot shape and sLive;
ROOT3407.outPackedStep3407 supplies exact output shape/update once old
row bits are transferred. Preserve the old prefix by using SearchSame
at every earlier row and its successor plus rank-header transfer.
Z3403 now has actual initial grid, so completing both live and freeze
prefix advance will supply the last premise of ROOT3399.searchPrefixTotal.

**Final live field assembly checked:** SearchPack3404 proves
searchWorkBelow3404 and packSearchFields3404. In arbitrary PA, given
internal target row≤T, planned state/input bounds, three genuine beta
arrays of old/new work heads and writes, old/new output lengths and
actual output trit parameters, constructs one numeric marked history
of exact searchArea length. Rank and every non-target row are preserved;
all actual state/input/head bits, both cell bits and entire output
length/payload obey the exact one-hot/write/copy/emit relations
simultaneously. It uses ROOT3407.outRule3407 and exact conjoined literal
row predicates, not arbitrary assumed row completeness. SearchPlan3407
provides the actual commands independently; converting all three beta
arrays and reconstructing live step/shape plus old prefix remains to
be done (not claimed here).

Verification: 15 principal Lean prints (0 free), all foundational
propext/Classical.choice/Quot.sound only, no sorryAx, Lean 4.26.0 pinned.
Replay from bounded-repro root:
`bash research/atg/continuation/C3401_C3408/D3404/replay.sh WorkRule3404 WorkOffsets3404 SearchStatic3404 SearchKeep3404 SearchFreeze3404 SearchPack3404`.
ROOT3407.OutRule3407 must already be built. Historical and checked
prior role objects and Mathlib cache are reused. Native controls:
`python research/atg/continuation/C3401_C3408/D3404/controls.py`.
