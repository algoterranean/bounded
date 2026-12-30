#!/bin/bash
set -e
cd /workspace/scratch/b5b7365c2bdb/bounded-repro
R=research/atg/continuation
P=$R/C2577_C2584/L2581
"$P/replay-prior.sh"
for m in NumericLength2581 RecordBounds2581 TerminalFinite2581 SatScan2581 TerminalScan2581 TerminalTotal2581 BadGraph2581; do "$P/run.sh" "$m"; done
P=$R/C2585_C2592/L2589
for m in FirstFailure2589 FailureWindows2589 WindowGrowth2589 StandardEscape2589; do "$P/run.sh" "$m"; done
P=$R/C2593_C2600/L2597
for m in Totalization2597 PaidGraph2597 PaidEval2597 GuardedTruth2597; do "$P/run.sh" "$m"; done
P=$R/C2609_C2616/L2613
for m in ArithmeticUltra2613 PAUltra2613 AllGuards2613 Pi1Guard2613 PurePi12613 EscapeExact2613; do "$P/run.sh" "$m"; done
P=$R/C2617_C2624/L2621
for m in SigmaBase2621 SigmaPrimitive2621 SigmaDual2621 SigmaChecker2621 SigmaBad2621 BadDelta2621 DeltaClosure2621 LiteralBounded2621 LeastDelta2621 Sigma2Native2621 Pi1Exact2621; do "$P/run.sh" "$m"; done
