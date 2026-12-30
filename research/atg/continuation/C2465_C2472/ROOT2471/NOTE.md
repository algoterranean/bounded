# Seven headline formalizations complete

Lean 4.26.0 successfully checks `SevenAccepted2471.lean`: I1–I4
(independence), U1–U3 (unprovability), and the I3/U2 bare-theory
corollaries. Every printed transitive axiom set consists exactly of
`propext`, `Classical.choice`, and `Quot.sound`. There is no
`sorryAx`, added foundational axiom, or extra implementation/model
existence hypothesis.

The final two results retain their original assumptions:
I3 takes standard `PneqNP` and an actual globally safe native BRCP
checker for legal generator/pack and ordinary unary polynomial-time
regions; U2 takes the same BRCP/safety assumptions without PneqNP.
The conclusions concern the original annotation-free binary terminal
decision formula in the specified actual S2 presentation plus the true
universal/open and extra axioms. Bare corollaries follow by inclusion.
The previous five theorem statements are unchanged and reproduced in
the aggregate. This is a verification of the conditional manuscript
results, not an unconditional resolution of P vs NP or a claim of
independence under PneqNP alone.

## Closing the final implementation gap

* `ActualClean2471.nativeClean2471`: a native WRep producer compiles
  to a real ordinary clean word-output Turing machine. A buffered
  physical terminal grid preserves raw output, including trailing
  zeroes; extraction compacts and removes both anchors/marker.
* `TaggedBody2471`: actual physical entry and exit shims reduce the
  corrected infinite-tape body equivalence to a real tagged clean
  transducer, with at most four extra transitions.
* `StageBudget2471`, `PhaseLengths2471`: exact stage-specific length
  and clock bounds, polynomial in the already-paid dynamic ticks and
  raw input size. No global polynomial bound in an unpaid variable
  exponent is presumed.
* `FinalBudget2471.actual_body_closed`: constructs a single actual
  native body and proves both BodyEquiv and MalformedEquiv; the two
  paid variable clocks and full runtime-dependent source executions
  are supplied by the independently developed A, D, G, L, R, Z modules.
  The source is compiled, not axiomatized.
* `SevenAccepted2471`: applies BodyOnly2463 to the actual physical
  body, discharging the remaining machine-existence obligations and
  closing I3/U2 under exactly the stated manuscript hypotheses.

An independent replay rebuilt FinalBudget2471 and SevenAccepted2471
into a separate output directory and passed both checks; the latter
printed all seven headlines and both bare-S2 corollaries with only
ordinary Lean foundational axioms. The proof replays against the pinned prior dependency artifacts using
`check.sh`. The complete transitive dependency tree is extensive;
checking the aggregate is not a claim of a from-scratch rebuild of
every unrelated repository module. No GitHub push was performed.
