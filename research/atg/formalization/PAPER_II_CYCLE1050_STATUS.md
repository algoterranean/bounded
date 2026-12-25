# Paper II Cycle 1050 — actual virtual read-only input wiring

Pinned Lean 4.26.0 / pinned Mathlib; nine new modules, 34 theorem
declarations, all printed dependencies standard propext/
Classical.choice/Quot.sound or none. No sorry/additional axioms.
Previous source files unchanged.

* PaperIISourceVirtualInput (12): exact native source replacement
  of physical read-only input by two coordinated virtual sectors:
  shifted bit data with blank right sentinel, and separate left
  origin marker. Both heads move in sync, including original
  clamped left/right boundaries; actual external input ignored.
  Two source work tapes and genuine append output (stored in
  fifth virtual sector) preserved exactly.
* PaperIISourceVirtualWhole (3): complete chronological original
  native search run on supplied virtual input; both virtual input
  sectors immutable, actual external head unchanged, exact output
  buffer and length. No externally chosen answer.
* PaperIISourceVirtualPackedRelation (1): generic real native
  full-table row and packed data/head update correspondence from
  an arbitrary supplied initialized configuration, not limited to
  blank source origin.
* PaperIISourceVirtualPhysical (4): real ONE-work native packed
  simulator executes the actual source step on the supplied
  read-only input, 40L+152 physical elapsed bound per step.
* PaperIISourceVirtualPhysicalRun (2): entire physical packed
  source prefix at polynomial actual elapsed cost, exact real
  fifth-sector append buffer at terminal/prefix.
* PaperIISourceGeneratorWire (5): first-source native generator
  stores each actual original append directly in shifted input
  data sector and advances synchronized origin track, leaves
  fifth virtual source sector blank. A real prelude initializes
  origin marker, no guessing, no reconstructing source output.
* PaperIISourceGeneratorWireWhole (4): whole source generation to
  exact input representation, plus actual native virtual head
  rewind using genuine origin track, preserving the generated
  word and all other source data.
* PaperIISourceGeneratorPhysicalWire (1): actual two-work physical
  packed clocked generator runs on original read-only input and
  leaves precisely the shifted emitted word and origin marker
  track in real packed sectors 2/3 and blank 4. Preserves genuine
  actual old-clock result; no unmarked failure masquerading as
  an accepted answer.
* PaperIISourceVirtualReady (2): exact physical handoff conditions:
  cleared virtual work sectors 0/1, generated input and origin
  tracks at virtual origin, fifth sector blank. Actual physical
  one-work second source runs from that supplied representation.

Exact remaining wordComp implementation: physically clear and reset
virtual work sectors 0/1 after first packed generator, while preserving
actual generated input/marker/output sectors; link the virtual head
rewind, freshly prepared internal clock, actual second interpreter and
final sector drain into one total native two-work machine. The
Ready premise is not asserted automatically supplied. No global
wordComp or new RemainingKernels closure field yet discharged.
No full Paper II independence proof claimed.
14f4c4ccacff037e996cbfeaf1d09a45eeaea29db6744d750c9932547d7367ea  PaperIISourceVirtualInput.lean
9eefdf8ba8ebc1c1aa954ed0a6cca0319f80d48120eb27e2f140c6da305b5ca5  PaperIISourceVirtualWhole.lean
eca3b5db91fb44c1d5f7b5556206b471968a786fa7f1d15896385db99b79bb66  PaperIISourceVirtualPackedRelation.lean
c3a4e2244232e6e397afa4d4a849e23b3c8da4b21269605bc58db9e7d488c01d  PaperIISourceVirtualPhysical.lean
65fef5072be67900ed874859ff442054a952f3b3d147fb714e47bcd3e5ec5a28  PaperIISourceVirtualPhysicalRun.lean
0a3fcb7cf8cb301b3f643e69821cad0aa6fed907ff09cf170cf214f47a988bef  PaperIISourceGeneratorWire.lean
dd72b78d3a05d44253563f460fa90878c8abb69f45988a98054a360b6b3db5c3  PaperIISourceGeneratorWireWhole.lean
145ca2300ec7c71c9ef63f755a2e09e1af507fa2a4b8a04c0655600d6946ca88  PaperIISourceGeneratorPhysicalWire.lean
52a1a1faf663fad2cf8d1f0138a3b50a8fb2c4393908571a2c5ddff5cb4801be  PaperIISourceVirtualReady.lean
