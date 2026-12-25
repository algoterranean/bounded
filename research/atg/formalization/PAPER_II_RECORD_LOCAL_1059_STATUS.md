# Cycle 1059 — native measured selection and actual step envelope

Checked:
- Selection: 11 declarations. Real native rank-row lookup and fixed base-4/base-3 unary address construction; exact ordinary rowIndex and actual lookup.
- Sensors: 6 declarations. Genuine native measured input/work symbols converted to unary (input walls and one-hot work head), from fixed sensor tests, not external symbol claims.
- MeasuredRule: 13 declarations. Native measuredRule computes codeRecord of actual original Native.actualRule on canonical physical before state and actual table for legal live state. It does not trust supplied index, symbols, or row.
- EnvelopeBase: 9 declarations. Native before/after fixed field projection, actual hot-index live test, actual rank cap/new rank row lookup and measured rule.
- Envelope: 5 declarations. Native stepEnvelopeCheck and local-record compiler BRep on envelope of actual canonical physical row fields. Separate live selected check and frozen exact before/after equality checks.

These 44 declarations are owner pinned Lean PASS with ordinary Lean axioms only. They are a major local transition milestone, not a full flat supplied trace verifier. Original flat packing, global table and row shape validation, canonical output extraction, and chronological aggregation remain separate obligations. Exact semantic assembly below, if finished this wake, connects the dispatcher to Native.step on canonically shaped legal records.

Final freeze: EnvelopeBaseExact, EnvelopeExact and Frozen are drafts unless explicitly included in a later verified audit. They contain planned full canonical semantic reconstruction/live/frozen equality; this wake does not yet claim their conclusions. The native measured_rule and genuine dispatcher BRep above are verified.
