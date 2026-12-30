# L3093 — chronology via actual raw stroke count, not a recursive host parser

An original raw literal has sign token, a+1 unary strokes, end token.
The historical machine consumes three physical steps per token, and
then rewinds a+1 cells including origin. Consequently, at the start of
each literal or clause delimiter (not at interior stroke tokens), its
physical time relative to the parser origin is

    tau(t) = 3*t + number of raw 100 tokens strictly before t.

This follows for a literal from the entire source RawLiteralI interval,
not a presumed finite descriptor sequence. The rewind contribution
is exactly the count of strokes, so no separate primitive recursive
schedule of literal lengths is required.

Verified components:
* PrefixSum3093: literal PA beta-history existence and unique output
  for arbitrary numeric summand graph with totality and single-valued
  hypotheses. Actual internal induction and beta append, no external
  finite Nat sequence.
* IntervalCore3093 and IntervalBound3093: genuine literal guarded PA
  induction for constant-addend intervals and 0/1 interval bounds.
  Both arbitrary internal interval length and start allowed.
* StrokeCount3093: actual raw bit relation 100 iff the historical
  GlobalRawCode token 4, an exact literal arithmetic 0/1 increment
  graph, existence of its actual beta count on all internal N.
* CountInterval3093: the count over an internal all-stroke interval
  increases by precisely its length.
* RawPartition3093: actual raw literal occupied interval uses only
  sign/stroke/end tokens; distinct sign positions in a token-unique
  window have disjoint literal intervals.

Full compiler from GlobalRawGrammar and prefix truth to the arbitrary
literal schedule of L3085 remains to be proved. These are genuine
chronology and grammar structure lemmas, not a proof of whole CNF
trial or global native W in PA and not an independence result.

Final extensions checked:
* LiteralChrono3093: historical RawLiteralI gives exact count
  difference a+1, and the parser-time expression above at adjacent
  endpoints agrees with the native one-W literal run length
  3+3*(a+1)+3+(a+1). Ordinary opening/closing delimiter contributes
  exactly three physical steps and no extra stroke count.
* ParserTimeBound3093: count ≤ t, and parser time strictly increases
  between different token starts, with exact bound τ(t)≤4*t, all
  on arbitrary internal indices before N.
* ClausePartition3093: the historical clause grammar has no internal
  opening delimiter; distinct global raw clause windows have
  disjoint ranges.
* ClauseTruth3093: literal name and polarity are unique at a sign
  position in a token-unique window. The actual clause prefix hit
  value is the existence of an earlier raw literal with true linked
  assignment bit; passing the literal updates exactly by OR of
  current truth and old prefix hit. Thus the semantic clause bit for
  an arbitrary number of internal literals is defined directly, not
  assumed as an external recursion.

Next step: express this graph (actual raw literal or clause range,
beta prefix count, prefix-hit truth and numeric phase offsets) as
one literal arithmetic row selector for ScheduleGrid3085 and prove
selected row uniqueness and complete original transition/shape
coverage. No claim that this step or the full solver history is done.

Replay:
```sh
bash research/atg/continuation/C3089_C3096/L3093/replay.sh PrefixSum3093 IntervalCore3093 IntervalBound3093 StrokeCount3093 CountInterval3093 RawPartition3093 LiteralChrono3093 ParserTimeBound3093 ClausePartition3093 ClauseTruth3093
```

Final author outputs: 28 clean principal, zero axiom-free, no sorryAx.
