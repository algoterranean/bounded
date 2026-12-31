# Z3427 — exact actual grammar width, maximum literal name and assignment length

This closes ROOT3423's unverified upper direction and A3417's explicit
semantic width-to-variable count gap, in arbitrary genuine PA models.

## Exact grammar theorem

For any actual marked raw token stream with `GlobalRawGrammar` and
actual maximum zero-based variable name cap (`MaxName3331`), its
longest raw stroke run `MaxRun` is **exactly cap+1**, not only a bound.
More strongly, `positiveMaxName3427` constructs the actual maximum
name from a positive realized longest stroke run. Zero raw max occurs
iff no `Name3331` literal exists.

`strokeBlockOwner3427` is the upper-direction core. For a nonempty
raw stroke block beginning at s and ending within N, the first
physical triple 100 has actual raw code 4 (ROOT3423). GlobalRawGrammar
provides a real containing clause-window and its local coordinate j.
ClauseGrammar's exhaustive literal owner relation and actual code
uniqueness exclude both delimiters. Its containing literal spans
sign at i, name+1 strokes and code5 terminator at i+name+2.
Actual code uniqueness excludes the sign; hence j≥i+1. The block
cannot cross the code5 terminator: if that coordinate were inside
the block, its actual raw bits would also be stroke100, contradicting
strokeCodeExact3423. Exact PA addition/difference cancellation
therefore bounds the block length by name+1. The literal owner itself
constructs an actual Name3331 witness. MaxName bound gives cap+1.
The existing lower theorem nameStrokeBlock gives the reverse
inequality. No external finite or approximate parser proof.

A positive realized longest block has an owner name. Its length is
bounded above by that name+1 and below by its actual full stroke run;
the same lower property bounds every other name. This is a genuine
maximum-name existence theorem for nonempty literal input, without
a preselected cap assumption. If there are no literal names then
the physical width is zero. Empty raw words and grammatical empty
clauses can have no names. GlobalRawVerifier explicitly requires
an actual MaxName (and all-hit assignment), so cannot use its
nonempty-name characterization as an equivalence to the historical
native raw_verify empty-word special case (which accepts [] with
empty unmarked assignment). The grammar-width theorem treats zero
separately; no false positive-branch claim.

## Actual physical execution linkage

- `semanticGrammarWidth3427`: any existing actual genuine historical
  search width context at A3417's explicit paid horizon, grammatical
  input and cap, reaches actual original state10 with exact unary
  width cap+1.
- `compiledGrammarWidth3427`: from actual historical source decision
  static code alone, one actual compiled internal search code works
  for every marked grammatical input with supplied maximum name.
  The genuine full finite history and width exit are constructed,
  not supplied as a simulated execution premise.
- `verifierGrammarWidth3427`: for any actual GlobalRawVerifier
  assignment, both the physical width cap+1 and the exact marked
  assignment length succ(cap+1) and marker at cap+1 are obtained
  from the actual historical verifier. Width is payload length, not
  the extra marker.
- `compiledGrammarTotalWidth3427`: same actual compiled code works
  for every marked grammatical raw input with **no MaxName or
  satisfying-assignment premise**, including no-name branch. The
  width run itself yields either width0 and no Name, or actual
  MaxName cap and width=cap+1.
- `compiledGrammarNonemptyWidth3427`: if at least one actual Name
  exists, cap and physical width cap+1 are derived; no supplied cap.

These are actual width-scanner execution and parser/assignment
representation theorems, not full W_e greedy SAT witness execution,
correct output, polynomial full-machine time, D↔PosFast, or ordinary
P vs NP independence. Source decision static validity does not say
it decides SAT. Later wrapper input-back/copy/query/emit phases stay
separate.

## Verification

Four source modules, 15 fresh printed Lean audits:
GrammarUpper3427 6, GrammarWidth3427 4, MaxNameExist3427 3,
GrammarTotalWidth3427 2. All pinned Lean 4.26.0 standard axioms only,
zero axiom-free, no sorryAx/errors. Complete sources/logs hashed;
source-local checked object hashes separate.

Actual native original Rect/IndexedKernel controls with q=1,2,3:
54 legal raw formulas (actual raw_verify accepted assignments),
564 literal owners and all 16,220 nonempty stroke subblocks checked
against their actual terminating literal and max name. All 108
wrong-width assignments rejected. Actual physical width exit over
19,659 standard elapsed steps agrees exactly. Nine no-name width
zero exits for empty raw and empty-clause streams, distinguishing
native raw_verify empty raw and empty clauses. These are finite
native corroboration separate from the all-model Lean proofs.
Replay script fresh-compiles the four source modules against the
exact retained checked historical/research dependency cache and
runs actual native controls.
