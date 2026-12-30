# A2470 — exact paid unary clock physical machine

Two kernel-checked modules construct and analyze an ordinary physical repeat loop.

- PaidClockBody2470: increment is an actual native WRep operation on a ConePack triple, bounded candidate test is A2462's exact physical BRep, and tagged transducer writes a one-bit control prefix. A concrete one-state ordinary TM erases this tag and moves the head one position right; ACCEPT continues and REJECT ends the repeated loop. It is mathematically correct on infinite TapeEquiv, not impossible allocated zipper equality. Actual TM sequential and repeat composition gives finite runtime bounded by the sum of paid polynomial candidate costs, yielding (b^d+1)*(eval p (2*(b+b^d+d)+7)+1).
- PaidClockContext2470: generic actual repeated transducer loop, preserving arbitrary context x in the fourth field of canonical encode [U b,[],U d,x]; exact physical output encode [U b,U(b^d),U d,x]. Context is carried unchanged, including trailing false bits. Paid time bound (b^d+1)*(eval p (2*(b+b^d+d+x.length)+9)+1) is explicit. For historical dynamic source routines b=raw length+2 and d=degreeWord.length+1. The one-machine loop uses runtime clock tests, not an assumed uncapped variable-power oracle.

Both actual ordinary-machine existence theorems have exactly one implementation hypothesis, uniform ∀ f,WRep f→CleanPolyTimeFunction f. This remaining native-to-clean-ordinary output bridge is under development by L; when it passes, instantiate both immediately. No mathematical BRCP premise needed for the paid loop. No claim of complete I3/U2. All audited declarations standard Lean axioms only, no sorryAx. No push.

## ROOT2471 integration

The implementation hypothesis is now fully eliminated by the checked nativeClean2471 theorem. ActualPaidClock2471.lean proves actual_context_clock and actual_paid_clock, with no implementation hypotheses at all. Both final axiom reports show only propext, Classical.choice, Quot.sound. The precise runtime and exact context-preserving tape specification above are unchanged.
