# G2444 — direct formed physical tableau witness lift and projection

This cycle closes the actual represented lift and projection machinery for
the chosen local relative-stack tableau, not all of FixedCook. The actual
formed raw historical formula producer and exact acceptance preservation
for that producer are separate obligations being attacked by L2445.

## Checked components

* TupleWords.lean: actual polynomial-cap full word producer from ordinary
  P presence/bit query deciders, using A2438's actual tuple_P_formed,
  actual ordinary certClock, and G2436's marked output code. The full
  numerical advice hull is genuinely closed under this fixed producer.
  This is a generic useful auxiliary result; it does not assert the
  necessary P query machines for an arbitrary Cook generator.
* Projection.lean: exact arithmetic / little-endian slice identity.
  For marked historical SAT assignment a and paid width d, the actual
  formed projectTerm returns (a/2)%2^d, which is decodeBits of the actual
  physical certificate slice (assignment bits drop chart bit, take d).
  Exact marked-word projection and full numerical advice closure are proved.
* TraceQuery.lean: actual formed physical TM indexed prefix run through
  time j≤paid T. Uses A2438.runCode, the actual prefix clock, same fixed
  initial configuration and physical capacity; proves exact packed
  configuration and all four field values (state, head, left/right stack).
* RowQuery.lean: exact actual one-hot relative stack row field checker
  matching the L2445 layout: k+2 states, 4 head symbols, 4 symbol booleans
  per slot on each padded stack. Absent positions are blank. The physical
  base-four stack digit and getD blank agree exactly. One-hot row query
  is a formed term, not an extra P machine assumption.
* ValuationLift.lean: actual formed direct marked whole valuation
  construction for the local tableau. Actual raw input is
  encodeSD(rawTuple x,paddedBits d w), with d=width.eval rawTuple.length.
  Numeric witness bound pays zero padding, marker and exact input framing.
  Time T and B=raw.length+T+1, F=k+6+8B, and total width L=d+1+(T+1)F
  are computed by actual formed bit-length clocks. Chart bit true,
  first d native witness bits and every time-major row bit are compiled
  explicitly. valuationTerm_exact produces exact marked numerical
  valuation without assuming any separate P bit-query machine.
* ValuationList.lean: the above result equals markedWord of the actual
  List.ofFn valuationWord of the physical row semantics. Exact chart/witness
  prefix slice and numeric padded witness bits. valuationLift_rep proves
  full advice closure on a large set of width-valid numbers; importantly
  total_valuation_rep proves unconditional total formed lift closure even
  on malformed or oversized witnesses, as Strict.liftRep requires.
* ValuationAddresses.lean and ValuationBridge.lean: exact chart/input/row
  addresses and extensional identification of the entire physical
  valuation word with any local program's exact run assignment once its
  row recurrence agrees with physical steps.
* LocalStackLaw.lean: actual tape move locality and exact boundary blank
  guarantee for padded slots through T. A left/right move only uses
  adjacent relative stack cells, and insertion uses written symbol.
* StrictAssembly.lean: adapter for root's actual sameSolver, conditional
  on an actual formed query and standard acceptance preservation of its
  historical emitted raw clause word with the already fixed lift and
  projection. No query/lift/project representation assumption remains;
  all three are actual formed evaluations. fixedCook_of_physical reduces
  FixedCook to this specific physical endpoint (not to an assumed generic
  compiler). A SAT solver D with actual terminal evidence remains
  independent.

No archive edit, commit or push. See per-file Lean logs and replay script.

Ten new modules compiled, 49 theorem declarations, 31 explicit key theorem axiom audits, no sorryAx or custom axioms.
