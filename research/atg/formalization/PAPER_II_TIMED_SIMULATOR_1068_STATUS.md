# Cycle 1068 complete native timed donor serializer

`PaperIIControllerTimedSimulator.lean` completes the exact standard-native source-to-timed code compiler. It imports the five owner/audit checked Cycle1067 finite-table dependencies, then proves all six fields of the actual PCMTimedSimulator.action on every legal scanned timed state, literal rowBits and exact positive state/row counts. The final machine is assembled using the previously verified native parameterized map and flatten, whose input is the actual marked five-work source code, and returns the actual marked two-work timed native code. No arbitrary source code is asserted legal, no semantic oracle is consulted, and no supplied selector/row is assumed.

Exact declaration:

```lean
ATG.PaperII.ControllerTimedNative.serialize_rep_exact :
  ∃ f : Word → Word, WRep f ∧
    ∀ P : PCMDecisionFull.Spec,
      f (markedCode .decision (PCMDecisionFull.code P)) =
      markedCode .decision (PCMDecisionTwin.code (PCMTimedSimulator.spec P))
```

Pinned Lean 4.26.0 logs /tmp/controllerTimedSimulator1068b.log, exit 0; eight #print axioms lines, only propext, Classical.choice, Quot.sound. SHA256 3c0b5019e9e31a481acaa25b4e1263adb458cc16b6caba6c5c3ed0e770d3574c. The earlier Cycle1067 unverified draft remains as archival context, not an active source.

This closes the timed donor part of PreExact. The separate degree-clock/two-clock wrapper, final search output wrapper, and all-way composition are not proven by this module alone.
