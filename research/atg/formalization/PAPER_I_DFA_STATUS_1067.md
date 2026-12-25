# Paper I thm:revdfa — Cycle 1067 exact reversals and remaining scope

Eleven new immutable modules, 75 owner-verified theorem declarations with
printed axioms; no sorryAx or custom axioms. Independent replay requested.

* PaperIDFARect (5): generic actual bounded rectangular relation emitter
  in arbitrary V0 models. Real number division/coordinate cover.
* PaperIDFALayer (7): actual source/layer/terminal functional graph,
  all transition rows and quotient coordinates, as in manuscript.
* PaperIDFASinglePath (12): literal closed RUN and one-hot SinglePATH
  equivalent semantically in every V0 model. Actual graph construction,
  bounded induction on genuine supplied graph path, complete represented
  DFA run extracted; reverse from both transition matrices equal.
  Conversion to conventional bounded-sequence encoding of SinglePATH
  still needs independent exact proof.
* PaperIDFAProductIndex (5), ProductMatrix (7): actual polynomial-size
  product DFA with live time, first-one-position or invalid sentinel,
  target-state coordinate, permanent sink after horizon, and actual
  bounded-comprehension transition matrices and acceptance set.
  Equivalent to manuscript parser-mode/balance-counter proof, using
  simpler first-one position and a separate invalid sentinel: the
  physical state count is 1+(h+1)(h+2)m, not printed 1+3(h+1)^2m.
* PaperIDFAProductPrefix (5): bounded induction on the represented
  supplied error run, and actual full target run extracted whenever
  length >= h.
* PaperIDFAParserInvariant (10), ProductCorrect (4): genuine bounded
  parser-block invariant, short word correctness for any represented
  actual raw word and supplied run, including malformed order and
  trailing zero words. No standard-only state simulation.
* PaperIDFAErrorReversal (11): literal full WLFormula true/false for
  bounded 2m and arbitrary raw lengths; exact language and full formula
  semantics. Every error (W_fin, W_L, W_L^2m) implies RUN. W_fin implies
  both W_L variants by actual promise word comprehension.
* PaperIDFANumones (4): actual saturating counter transition matrices,
  RUN supplies exact full represented onehot prefix counting rows,
  bounded induction proves no saturation before the requested horizon.
* PaperIDFAErrorProfile (5): exact literal WFin iff RUN and PHP in every
  V0 model. Both WL forms iff RUN in every V0 model satisfying PHP;
  all three W forms equivalent there. W_L^2m implies W_L without PHP.

## Remaining exact obligations

The remaining key mathematical implication in the bare V0 semantic
reversal is that the actual represented NUMONES array forces PHP.
It is standard VTC0 background but not yet kernel checked here. A
direct proof should compare counts of a one-hot injection by rows and
columns using a bounded collection of rectangular prefixes, not use
an unbounded external list or assert PHP as an extra bare-V0 axiom.
Need conversion between one-hot and Nguyen's standard bounded sequence
notation for SinglePATH; actual distinct-prime model omission via fixed
counter then standard truth of W variants; Ajtai's PHP unprovability
proof and VTC0/VNC1 provability still prior literature rather than
newly formalized. Custom derivation/completeness not mechanized.
