# L3269 — actual native deterministic cross-horizon row comparison

This cycle continues the exact literal all-PA-model simulation from L3261.
Same represented code and input, arbitrary internal dimensions and horizon.
The objective is to verify that a physical live-through-bound trace excludes
every alternate literal firstRecord at that bound, not to assume this
from ordinary standard arithmetic.

The checked ActionUnique3269 proves uniqueness of literal trit moves,
bounded input-head moves and the original input-symbol relation, dealing
with zero, right endpoint and interior bit cases in an arbitrary literal
PA model. The checked RowEqual3269 defines direct equality of actual
state, input, head and paired cell bits at two different physical layouts.
It verifies initial-row equality across horizons; actual read results
agree when the compared row bits agree. Head positions are restricted by
shapeI2997 to the row number, so the old larger trace's active head is in
the common short tape region. No shortcut using a standard finite machine
is used; all values and indices remain internal.

WorkUnique3269 proves uniqueness of every physical work-head placement and
both cell-write bits across the two horizons. The old head matches via
one-hot, actual code action trits are unique, original movement relation
forces equal new heads, and actual update frames yield unchanged cell bits
away from the one written position. LiveUnique3269 combines exactly the
five native read trits, unique input symbol, actual scanned table row,
RankCopies3237 native destination uniqueness, input and work updates.
StepUnique3269 derives identical actual successor rows when the smaller
history's current row is live (thus both have the same live state); it
uses the exact old dynStep formula and not a new abstract transition.

RowEquation3269 is a literal two-sorted row bit-equality checker of the
actual different horizons' state, input, head and paired cell addresses.
It uses the actual trueChecker3157 compiler to arithmetic DFormula and
proves exact equivalence to RowEqual3269, not merely a semantic relation.

TraceUnique3269 now proves the central cross-horizon uniqueness theorem:
given full native histories with common represented code and input and
shorter horizon Z≤T, if every row <Z of the shorter one is live, ALL
rows ≤Z agree on actual observable physical fields in their common
width. The proof uses boundedEqD3269 in object PA induction. In particular
the result applies to the whole prefix of an actual firstRecord, including
the terminal row. This does not require code correctness on SAT inputs.

TimeoutExact3269 uses the actual original firstRecord plus clipped-clock
equivalence to extract any competing NumericTerminal with the same code,
input and internal degree. Historical header dimensions force equal q,b;
marked input length forces equal n; actual uniquely represented polynomial
power forces identical bound. The competing record has elapsed t≤T and
earlier-live prefix; TraceUnique3269 forces its terminal flag to agree
with the allegedly all-live original row t, a contradiction. Thus
actualClockChoice3261's timeout branch really excludes every alternative
NumericTerminal for either sign at that degree. This is not simply a
statement about the chosen physical trace. Combined with L3261, the
arbitrary internal bounded native run is a genuine total computation
with either timeout or an actual signed terminal certificate.

TerminalUnique3269 additionally proves orderedTerminal3269: two actual
firstRecord histories at the same represented q,b,n and input, with
horizons Z≤T, must have Z=T and identical verdict. The smaller terminal
row must agree with the larger trace, so it cannot precede the latter's
first terminal, and the common one-hot state forbids opposite signs.
Actual header uniqueness and marked length uniqueness allow the same
parameter alignment for arbitrary competing represented record codes,
as in TimeoutExact3269.

No SAT correctness of arbitrary codes is asserted. The remaining
global conventional decision bridge is to package, over actual
NumericValid and arbitrary nonzero input, this unique signed/timeout
outcome into a uniform functional graph and prove its exact equivalence
to PA_TDec (requiring correct sign on EVERY input). None of the present
steps proves that global sentence, its negation, or independence.

## Reproduction

Pinned Lean 4.26.0 and historical/checkpoint cache per replay.sh. Run:

    bash replay.sh ActionUnique3269 RowEqual3269 WorkUnique3269 LiveUnique3269 StepUnique3269 RowEquation3269 TraceUnique3269 TimeoutExact3269 TerminalUnique3269

Nine modules, 19 principal axiom outputs (2 axiom-free, 17 ordinary
Lean axioms only), no sorryAx. Warnings are harmless linter messages
for unused premises in general helpers; no errors. Source SHA manifest
and independently named checked-olean archive are recorded.
