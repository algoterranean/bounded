# L3277 — literal PA bounded native deterministic outcomes

This is functional-graph integration of the arbitrary native machine
simulation L3253, exact physical first terminal and clock extraction
L3261, and actual cross-horizon determinism L3269. No fixed reserved code
or standard exterior polynomial degree is substituted. Every parameter
is an internal element of an arbitrary actual literal PA model.

Outcome3277 verifies the following.

* validStatic3277: original arithmetic NumericValid is precisely the
  existence of actual legal header/rank witnesses Static3229.
* nonzeroLength3277: every nonzero internal numeric word is marked with
  actual raw length equal to successor of some n. The original universal
  input quantifier is not silently restricted to standard or legal CNFs.
* powerFirst3277: any original NumericTerminal supplies the original
  literal firstRecord, exact exponent graph and clipped elapsed bound.
* verdictUnique3277: any two original terminal certificates for the same
  code/input must give the same sign, EVEN if their internal degrees are
  different. Actual header dimensions and marked length fix q,b,n;
  orderedTerminal3269 compares physical rows across all nonstandard horizons.
* physicalTotal3277 and physicalTimeoutExact3277: for actual valid
  code and any nonzero word, a native execution exists for ANY internal
  degree (including zero). Either timeout is demonstrated by an actual
  fully live physical history or signed NumericTerminal exists. Timeout
  is equivalent to absence of both signed terminal certificates, not
  just one unsuccessful choice of physical history.

No arbitrary code SAT correctness is inferred: physical total bounded
simulation exists even for an incorrect SAT algorithm or an algorithm
that never halts. Nothing here establishes whether PA_TDec holds in
all PA models, whether PA proves it or its negation, or whether P vs NP
is independent.

RunGraph3277 implements a literal arithmetic graph by composing the
existing verified terminalScanD true and terminalScanD false. Internally
it sets output=n+2y from the two actual Boolean terminal verdicts. It
proves opposite terminal signs cannot coexist, so outputs are exactly
0 (timeout/default), 1 (NO), or 2 (YES), and the graph is total and
single-valued for ALL e,F,d. For invalid codes or zero input, absence
of any signed terminal produces the graph's default 0; there is no
claim of an actual physical run for invalid inputs. For NumericValid
code and nonzero input, runGraphPhysical3277 proves exact equivalence
to the real bounded execution's physical outcome (actual full live
history or the original signed firstRecord certificate). This is not
the earlier exhaustive receipt search alone: the graph's correspondence
to a deterministic physical run is now independently proven via
arbitrary-code PA induction, physical cropping and uniqueness.

RunDelta3277 proves the literal arithmetic graph is Delta_1 in the
precise all-literal-PA-model normalization used by historical Sigma
and Delta structures. Its positive graph has a verified existential,
bounded matrix normalization from the original terminalScanD.
Its complement also has such a normalization: since the numeric
output is total and unique, nonmembership is equivalent to a witness
of a distinct valid output. This is a literal formula equivalence,
not an assertion that the underlying SAT algorithm has polynomial
time in the input encoding.

FunctionalD3277 verifies exactRunYes3277 and exactRunNo3277, and the
central actualFunctionalD3277: in every literal PA model, the original
PA_TDec holds if and only if there exist an actual valid native code e
and an internal degree d≥1 such that EVERY nonzero input F has actual
runGraph output 2 and satisfies original NumericSat, or has actual
runGraph output 1 and does not satisfy original NumericSat. The graph
is already proven total/unique and physically faithful for this domain.
In particular, output 0 cannot meet this correctness condition.
This is the conventional original sentence, not a selected externally
fixed exponent or a restricted family of inputs. It is an exact
all-model semantic equivalence featuring a literal arithmetic function
graph with both positive and negative bounded-matrix normalizations.
It does not construct a correct polynomial-time solver or establish
global provability/unprovability.

Optional duplicate closed syntactic wrapper Correctness3277/ClosedCorrect3277
was slow to elaborate and intentionally stopped after the stronger priority
semantic/functional graph bridge passed. These unchecked draft sources
are separately backed up outside the role directory and not counted or
included in the checked manifest. No false verified claim is made.

## Reproduce

Lean 4.26.0, historical archives and checked prior L-role dependencies as
listed in replay.sh. Run:
    bash replay.sh Outcome3277 RunGraph3277 RunDelta3277 FunctionalD3277

Four actual modules, 20 principal axiom outputs, all ordinary Lean axioms
only (0 axiom-free), no sorryAx or compilation errors. The next useful
step is to package the normalized literal graph into syntactic PA proof
transport and reason about specific proof-sensitive unprovability
hypotheses, not to treat total bounded simulation as a solution to P vs NP.
