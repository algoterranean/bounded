# Cycle 1062: native source recursion

Verified native mechanisms, in dependency order:

* `PaperIISourceRecursionShift.lean` (3 audited declarations): actual two-work search body shifted into five virtual tracks. Output is appended in the alternate shifted input sector, not reconstructed, with a real initial state/step setting its output head to 1. Both alternating sector orders work; dedicated origin track remains unchanged. Real `Native.step` theorem for arbitrary source body and legal supported inputs.
* `PaperIISourceRecursionReset.lean` (7): real role-sensitive packed reset, with exact 20L+56 steps for five virtual sectors. Clears old input and both work sectors, preserves alternate body output and origin, and resets all virtual heads to zero. Not an abstract tape replacement.
* `PaperIISourceRecursionVirtualRun.lean` (7): actual finite virtual trajectory and exact search-body simulation for every t<L and F.length+1≤L, input external head legal; source code and output genuine. Head/cell bounds at every intermediate row. Alternate physical data content equals the actual shifted appended output.

All three modules compiled independently by owner with pinned Lean 4.26.0 and explicit `#print axioms`, reporting only standard Lean quotient/propositional extensionality/classical choice where used. Audit replay separately pending. No `sorry`, custom axioms, or fabricated executions.

`PaperIISourceRecursionPhysical` is under elaboration and is not part of the verified list unless separately confirmed. It attempts the generic real packed simulation from a supplied shaped virtual row, followed by a real role reset; preserve as draft if final elaboration fails.

Scope: the native body is an actual fixed Search, not an oracle. The next input is the prior real output. The **complete** uniform recursive compiler is not yet proved: remaining actual cyclic linked code/controller alternating orientations, external iteration-index management, initial materialization and final output conversion, parameter/arity/cap composition, and the final UniformOp theorem. Search758 separately established an exact native bounded/truncated source one-step compiler; this is complementary and does not supply an unbounded native iteration controller.

Additional exact subset `PaperIISourceRecursionPhysicalStep.lean` (1 owner-checked theorem): arbitrary well-shaped *supplied* five-sector virtual row and actual native step are simulated by the real one-work packed simulator in ≤40L+152 transitions, exact physical state and cells; selected source row, external head motion, and per-field next contents are derived from native semantics. This is stronger than merely virtual simulation. `PaperIISourceRecursionPhysical.lean.draft` retained separately: intended full iteration + handoff not verified. No assertion of full recursion closure.
