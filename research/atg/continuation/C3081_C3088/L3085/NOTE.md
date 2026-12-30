# L3085 — literal original clause tokens, raw grammar and general row schedule

## Scope and verified advances

* ClauseTokens3085 verifies exact original 000 opening and 001 closing
  token transitions on a common physical W. Opening starts unsatisfied
  clause mode; successful closing returns parser base1 and advances
  input; unsuccessful closing enters actual carry state6, retains the
  input head on last bit and advances work head to cell1, preserving
  assignment and cursor zero.
* GrammarBits3085 bridges actual historical GlobalRawCode (token
  recognition) to physical original input bits and strict room for all
  three reads in an arbitrary PA model; no standard finite token index
  hypothesis. ClauseGrammarSteps3085 supplies the actual open/close
  dynStep directly from this raw grammar and actual physical frames.
* LiteralDynamics3085 factors out the full L3077 exact literal native
  dynamics from the construction of W: if the actual nine frame fields
  hold on a common W, every original three-step token and rewind step is
  proved directly for W. This allows reuse for a large parser history.
* ScheduleGrid3085 is a general actual PA comprehension construction
  of one marked native word from any literal arithmetic row graph
  f(k,h,s,p;rho), fixed linked assignment x and cursor zero. Its
  unique-graph condition is needed only for selected rows, with no
  external finite row list. It preserves all actual rank/header and
  original frame fields. This avoids needing an external number of
  segment-splices for a potentially nonstandard number of literals.
  It does not itself construct the schedule from arbitrary grammar or
  prove all dynamic/shape rows.
* GrammarLiteral3085 closes the spelling interface for historical
  RawLiteralI on a RawWindowCode of actual GlobalRawCode, with the
  literal sign determined by the represented polarity. It derives
  sign, all internal stroke token bits, terminal token bits and strict
  physical room; then invokes actual original same-W literalRun3077.
  Assignment limb index bound a<3N and total time room remain explicit.
* PreludeGrid3085 exports all actual initialization frames, allocation
  scan, assignment rewind, input reset and parser origin frame on one
  marked W. An arbitrary x can describe resulting frames; actual
  initialization dynamics require its bits to be false within n.

Remaining work: construct the literal schedule from the entire
GlobalRawGrammar using actual internal prefix chronology and clause
truth accumulation, integrate all trial/Val and carry/overflow, and
global terminal history. Not full PA W or ordinary D, not independence.
* PreludeDynamics3085 replays actual original dynInitial and all
  initialization dynStep phases in any single W with the exact
  PreludeFrames3085 record and false linked assignment. No requirement
  that W was the originally constructed prelude word.
* PreludeSplice3085 joins arbitrary actual parser-tail frames to that
  record at the exact physical initialization endpoint. Initial scan
  frames and all rewind/reset rows preserved; every tail row at or
  after endpoint preserved. Thus the parser schedule can be linked to
  initialization without invalidating any of the actual step proofs.

Final author replay 20 clean principal checks, 1 axiom-free, no
sorryAx. From repository root:

```sh
bash research/atg/continuation/C3081_C3088/L3085/replay.sh ClauseTokens3085 ScheduleGrid3085 GrammarBits3085 LiteralDynamics3085 GrammarLiteral3085 ClauseGrammarSteps3085 PreludeGrid3085 PreludeDynamics3085 PreludeSplice3085
```
