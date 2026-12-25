# Paper II Cycle 1051: genuine generated-word reuse with physical reset

Seven new Lean4.26.0 / pinned Mathlib modules, 30 separately printed theorem
declarations. Each actual compilation succeeded, with no sorryAx or new
axiom; full print-axioms records are in PAPER_II_CYCLE1051_AXIOMS.txt.

- PaperIISourceSectorReset.lean: 7. Actual finite one-work sector reset
  controller, and exact pointwise effects on flags/data, unchanged outside
  the processed cells; adjacent sectors survive.
- PaperIISourceSectorResetRun.lean: 6. Actual native transition and
  pair-prefix equations parameterized by a larger matching six-state
  region; final sector exactly reset in 2L+5 steps.
- PaperIISourcePackedResetFive.lean: 7. Actual five-sector controller
  clears old work sectors 0/1, preserves generated input/origin/output
  sectors 2/3/4, resets every virtual head flag to zero, and physically
  rewinds the single head to the old boundary. Actual q=51 terminal in
  20L+56 steps, with the old external input unchanged. No random access
  primitive or externally assumed clearing.
- PaperIISourcePackedResetReady.lean: 1. Actual terminal reset establishes
  the exact second-source Ready invariant, with real generated input
  and origin track and zero output.
- PaperIISourcePackedTwinLift.lean: 5. Genuine one-work to two-work
  native decision embedding, preserving actual original second (clock)
  tape and head, with exact prefix and first-terminal transfer to a larger
  native two-work machine.
- PaperIISourceGeneratedFullPacked.lean: 1. The actual first generator
  clocked trajectory returns the full five-sector Packed invariant,
  together with the generated word/origin/zero-output tracks.
- PaperIISourceGeneratedContinuation.lean: 3. Real two-work reset and
  second-source prefix execution equations with unchanged clock
  tape. The generated word is exactly the read-only second input.
  Arbitrary old track heads allowed. Second real prefix n represented
  at actual physical time ≤n(40L+152); exact fifth-sector output.
  A total source known to terminate at its own ordinary bound supplies
  a genuine terminal (no replacement clock or fabricated history).

These equations remove the actual physical generated-data reset and
second-phase readiness gap from Cycle1050. They do not alone prove the
unrestricted wordComp kernel: a single final native search table must
still link first generator, reset, second solver, and exact fifth-sector
output drain with a fixed polynomial original-input outer bound. The
parallel Paper II kernel task is constructing that link. No conventional
SAT independence, source-model closure, or LCC premise is asserted here.

Cumulative owner Paper II theorem declarations: 1196 (1166 through C1050
plus 30 here). Independent replay requested; exact source SHA inventory:
d9835113a57462b153a4402378feb6f92e7c3dbacc55c718ac83ec88eb30268f  PaperIISourceSectorReset.lean
324c064b580f21c1c97068c3f0f9b2032b23ead84759bcfb6b34287bd2f1296c  PaperIISourceSectorResetRun.lean
6c490fb5aa9ee08a20c0df729862a9673889890a6b4f5a72f7ac71e0db709ed1  PaperIISourcePackedResetFive.lean
85fbcba3c4ea66190de9e410290920f805d0749b630888f512d3be87f7b1811e  PaperIISourcePackedResetReady.lean
42ccdb9d2eb6589ab761f1a37b8b119c8fd8253e28b1801013771b8defaec022  PaperIISourcePackedTwinLift.lean
65fbedb54a000b46cd23887f550082048e0d1efdaf5b6b631512a96157a476a9  PaperIISourceGeneratedFullPacked.lean
75598b0337affc9821c458d4d6f2f1a1564c0b1b46cdb26a853030507bf0bac8  PaperIISourceGeneratedContinuation.lean
