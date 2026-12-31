# Late exact discarded work-cell tail theorem

`actualSearchWorkTail3419` is now fully checked. In a genuine original
full SearchPrefix at horizon T, any Z≤T and row i≤Z, every cell p with
Z<p≤T on either actual work tape is blank (historical pairAtI value0).
This strengthens the main NOTE's earlier scoped statement.

The proof uses the actual head hot shape bound oldH≤i≤Z, so a live
write cannot touch p>Z; the literal sWorkUpdate carry implies both
bits of that cell stay the same. Terminal freeze transfers both bits
through the original whole-row freeze. All work cells blank initially
by actual dynInitial. Literal tailFormula3419 checks both work tapes
and every p≤T with p>Z using actual dynCell at horizon T and historical
twoBitValue; exact DFormula guarded by i≤Z. Literal expanded PA
induction supplies all rows. In addition to the core cross-horizon
field comparison, this gives the discarded work-cell blankness
previously tested in finite fixtures. Head and output length slots
beyond Z cannot be hot by searchHeadWithin3419/searchLenWithin3419,
and output payload beyond Z is zero by searchCropOutputTail3419.

Three new checked prints (standard axioms only, zero free): workTailStep,
tailExact, actualSearchWorkTail. Total Z3419 20 final checked declarations
with the earlier core17, no sorryAx/errors. The original native controls
already checked all physical discarded tail bits; no additional
native counts claimed. Replay CropWorkTail3419 after six core modules.
This is a source-native all-model invariant, not an arbitrary malformed
record crop or a new SAT independence theorem.
