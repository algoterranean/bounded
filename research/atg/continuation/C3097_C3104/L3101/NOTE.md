# L3101 — actual literal PA syntax of historical raw parser source predicates

The previous L3093 proof identified exact chronology and grammar
partition semantically. ScheduleGrid3085 needs a literal PA formula.
This loop constructs the actual arithmetic formulas for its source
guards rather than assume they are definable.

* RawTokenD3101: exact historical GlobalRawCode with actual three bits,
  internal token index and original MCodeBit semantics.
* RawLiteralD3101: exact historical RawWindowCode and RawLiteralI
  in the arithmetic grammar, including arbitrary nonstandard unary
  name and every internal 100 token. Capture-avoiding general term
  application lemmas checked.
* ClauseD3101: actual raw code uniqueness from three physical bits,
  exact original BlockOK and complete ClauseGrammarI coverage formula
  with existential literal owner. All verified in arbitrary PA models;
  no independent V0 model-satisfaction hypothesis.
* PrefixHitD3101: literal PA predicate for prior literal true under
  actual linked assignment, exactly ClausePrefixHit3093. This supplies
  the clause-state accumulator directly, with L3093's exact OR update.
* ChronoD3101: literal PA formula for parser start time
  tau(t)=3*t+beta(u,v,t), no unrepresented recursion.
* PhaseD3101: literal chronological three-row phase graph for any
  finite native base-state offsets and actual numerical row/head
  coordinates.

These are model-level definability theorems for the actual source
grammar and exact phase schedule components. Remaining step is
combining owners and actual clause-state/chronology guards into the
one-W full row selector, proving single-valued and complete coverage,
then replay every original dynStep and shapes and whole trial.
No claim of full CNF parser or global PA W, D, or independence.

Final exact endpoint: LiteralPhaseGraph3101 literal PA formula
describes all physical rows of the half-open native unary literal
interval: three sign phases, every internal stroke k≤a (three phases),
three terminator phases, and all rewind rows k+p=a. State bases and
rewind state are numeric parameters to be supplied by the actual
prefix-hit/polarity/value graph. The endpoint belongs to the next
segment, avoiding duplicate ownership. The exact semantic graph
agrees with the L3077 chronological row specifications, subject to
the explicit phase state parameters. Combining these exact formulas
and proving global uniqueness/coverage remains open.

Replay all from checkout root:
```sh
bash research/atg/continuation/C3097_C3104/L3101/replay.sh RawTokenD3101 RawLiteralD3101 PrefixHitD3101 ClauseD3101 ChronoD3101 PhaseD3101 LiteralPhaseGraph3101
```

Final author output: 20 clean principal axiom audits, zero axiom-free,
no sorryAx.
