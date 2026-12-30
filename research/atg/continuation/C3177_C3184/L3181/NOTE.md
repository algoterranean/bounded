# L3181 — actual native shape/live row coverage

Native row semantics, arbitrary literal PA models; original fixed exhaustive historical SAT code. No alternate checker.

- PhaseBounds3181: exact finite sign/stroke/rewind phase ranges; literal input head endpoint equals 1+3 times exact next token index. Checked monotonic numeric arithmetic.
- LiteralRange3181 and DelimRange3181: every actual native literal/delimiter row has a valid input head≤n+1, tape head≤n, and live state <66. Use raw grammar's actual literal extent, exact token chronology and finite mode bounds.
- FrameLive3181: any actual RowFrame satisfying appropriate numerical bounds and s<66 has both terminal bits absent; exact earlier-live property under physical row agreement.
- ParserShape3181: **every physical parser row from entry through EOF before acceptance** has actual original normalized dynShape and both terminal bits absent, for any represented formula, assignment, and horizon, provided parser origin≥n and row within T. No assumption formula SAT required for local parser descriptors. ParserTransfer3181 transports all those shape/live rows to actual truncated parser on failing close via physical row agreement.
- ScanShape3181: exact ScanFrame of the actual initialization scan gives valid full original shape, tape trits and live state. Distinct from full marked assignment frame. CarryGood3181: complete shape/live for each actual carry, rewind, and reset frame with their physical head bounds; carry head≤row follows from start≥1, not standard-index assumption.

Next attach these now-checked row families to actual old initialized prefix splices, using full raw pre/post row agreement, then literal PA induction carrying shape + earlier-live on same W. Invariant original parser origin≥n follows from initialization and increasing chronological advance. Need all-row shape at terminal frame itself, actual marker and length, crop/repack exact horizon, and historical Val/outer Q. Common-T freeze still cannot count as firstRecord if terminal occurred earlier. No full PA W theorem, D theorem, or independence.

PreludeShape3181 proves every row in actual historical initialization (state0, state1 scan, state2 rewind, state3 reset before parser entry) has original conditional row shape and earlier-live; exact nonstandard arithmetic interval coverage. The scan proof checks all five tapes and every physical cell, not just active data. Thus all local row types now have a shape/live theorem, including full parser and earlier-live through failing carry and reset, separately from global shape/live induction.

GoodJoin3181: exact GoodPrefix (all earlier rows shape+live) transfer through full physical row agreement, and concatenation of adjacent index ranges. These abstract arithmetic joins are instantiated by the concrete parser, prelude and carry/rewind/reset row lemmas above; the whole iteration invariant is not yet assembled.

GoodGrammar3181 final PASS: actual historical dynShape and both nonterminal state bits are compiled to literal arithmetic DFormula via the existing general checker graph. Exact universal earlier-row GoodPrefix D predicate and strengthened ReadyGood predicate (ReadyInit ∧ n≤origin ∧ all earlier rows good) are checked for every literal PA model. Next use this exact ReadyGood grammar in induction rather than assume an abstract predicate. Final: 21 principal clean Lean checks, no sorryAx; 11 modules.

Replay from repository root:
  bash research/atg/continuation/C3177_C3184/L3181/replay.sh PhaseBounds3181 FrameLive3181 LiteralRange3181 DelimRange3181 ParserShape3181 ParserTransfer3181 ScanShape3181 CarryGood3181 PreludeShape3181 GoodJoin3181 GoodGrammar3181
