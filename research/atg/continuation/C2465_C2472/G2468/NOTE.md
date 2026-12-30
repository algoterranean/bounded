# G2468: actual dynamic guarded pack checker, first row and tagged result

All source and logs retained here; no archive changes or push.

- DynamicSelector checks a fixed native boundedLeast first index on *runtime supplied* roster/pack fields (rather than fixed exterior source descriptors). Exact default and first matching row semantics are proved for every arbitrary supplied pack word, including malformed pack and no match.
- DynamicStage executes the prior fully compiled data checker on the exact raw generator/producer outputs and independently checks actual packDecode validity, so the malformed default never becomes a matched stage. The native WRep output is [] if no guardStage applies, otherwise exact rowEncode of the earliest matching raw query. stageData_guardStage is definitional equality on actual clocked routine outputs.
- TagFields + TaggedResult physically compile both outcomes: if no match emit true::nextPayload; if a match emit [false,row.bit]. No new dynamic source or selector premise appears in actual_tagOutput on its explicit supplied runtime data.
- Actual input conventions: input m F G H = ConePack.encode [sourceSeed m,F,G,H], where F must be mark of physical raw formula for actual guardStage, and G,H are literal raw clocked descriptor outputs; resultInput adds the exact next workspace payload N as field 4.

24 printed clean axiom audits, standard Lean axioms only. This is a genuine complete fixed native final stage-data checker and tag renderer. It does not produce the variable-degree runtime descriptor outputs without paid input, nor establish the complete native physical loop. Upstream physical clocks, variable-code interpreters, initial/resume parser and downstream physical shims remain other work.

Additional complete physical stages:
- PaidFrames compiles unary base and degree, exact first clock input, paid source invocation on actual runtime descriptor and seed fields, second context preserving literal first source output.
- PaidPost compiles second paid source invocation, exact final stage frame, actual guardStage output; PaidTaggedFrames compiles canonical mixed tagged input, and a fixed dummy clock route for malformed input, avoiding any evaluation of actual potentially large source clocks.
- PhysicalPhases composes the actual ordinary clean transducers and actual context-preserving clock machine twice. It proves exact live and malformed physical programs via CleanOutputsWithin.seq, with explicit complete sum-of-five-phase budgets. PaidRunner remains the exact interpreter input to this assembly; the D runner closure is being independently compiled.
- ActualPhases instantiates D2466's fully compiled paid historical search interpreter including malformed-code rejection. Both actual_paidRunner and actual_phases_closed compile without implementation or computational premises. The entire fixed live and malformed ordinary stage machine now exists in Lean, with exact physical outputs, explicit paid five-phase time sum. ROOT absorbs this sum into the required stageBudget polynomial and integrates with the physical loop.
- Overall nine verified modules, 52 clean printed axiom audits. No unresolved paid interpreter or generic WRep→physical clean premise remains in actual_phases_closed.
