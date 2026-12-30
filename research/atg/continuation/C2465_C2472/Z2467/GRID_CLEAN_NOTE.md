# Supplementary physical grid cleanup

GridClean2469.lean is an independently repaired copy of L2469's cleanup draft, with unchanged namespace and theorem API, compiled in the Z2467 directory without modifying the L source. It imports the existing physical scan and actual compaction proofs.

The complete terminal cleanup run removes the final marker bit, traverses the compacted output without changing it, erases both physical anchor marks, and returns to the start of the output. The exact finite runtime is N+1+|w|+3 elementary ordinary transitions. The allocated blank tape cells remain tracked, so the final output is proven TapeEquiv to a fresh initTape w, valid also for the empty output. No impossible exact zipper-equality claim.

Two audited cleanup theorems compile with no sorryAx, using only standard Lean axioms. L2469 will assemble them with the checked per-column loop. No independent completion of the full BRCP controller or I3/U2 is claimed.
