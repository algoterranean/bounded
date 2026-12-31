# Z3355 — physically paid historical clock and exact true-open padding aliases

Two complementary exact kernels bridge the padding compiler and the historical clock check into the weak universal FP setting.

## Economical historical clock

For b≥2, t≥1, the capped power after min(d, log₂(t)+1) steps is exactly min(t,b^d). Thus the comparator can be implemented by bounded binary arithmetic with O(log t) iterations (each product has at most the combined bit lengths of b and t). One may test even enormous binary exponents without constructing an exponentially long rectangle. This does **not** pay for a historical packed clock: that literal checker requires a one-hot rectangle with d+1 rows and t+1 positions. Actual acceptance implies both d and t are strictly smaller than the receipt length and implies the economical comparator returns t. Conversely, if a represented physical pay word has length at least d and t, the explicitly constructed actual historical packed clock has length at most (pay.length+1)^2+1 and passes the original checker whenever t≤b^d. The construction guards payment before building the rectangle. The evident standard binary algorithms and true-open identities can be named using their FP/Cobham derivations, but this module proves exact standard semantics, not an all-model LPV interpretation of these clock symbols by itself.

The unary degree word pays the degree for the intended application; a new degree in a historical receipt must itself be physically paid. An efficient comparison in binary does not imply that such a receipt exists. Native controls: 2016 exact comparisons, 1745 accepted historical clocks, 1745 corrupted receipts rejected, 60 huge binary degree controls, 12 original Q checks (including local challenge semantics, not global NO correctness).

## Actual padding transfer under true open FP identities

PaddingAlias3355 uses the actual canonical marked raw syntax from OpenPad3347 and the original RawParser.verify characteristic. The represented cutoff's paid length is its actual canonical bit length, not its numeric value. Numeric pad, lift and project decode to the literal raw functions; lift and project preserve actual Val (including empty width); legal raw padding adds exactly 24 bits per tautology. PadSymbols ties each of six symbols to its standard actual numerical function. Existence is obtained from genuine Cobham derivations (padSymbols_of_cobham); classical Cobham characterization gives the external FP naming step for these simple parsing, repeat and copying algorithms.

For every LPV structure M satisfying every standard true open formula universally, the explicit standard-open witness transport identities imply model_pad_lift, model_pad_project and model_sat_pad. The last is exactly equivalence of the two existential Val statements on original and padded numerical words. No induction, collection, or PA segment assumed. U_QP includes these FP true-open identities. The model theorem assumes the symbols are the actual standard FP realizations, not arbitrary symbols with unconstrained meanings.

These results support the native-padding compiler; they do not on their own establish consistency of Good(d)+PowTotal(d), ordinary D, or independence of ordinary P vs NP.

## Historical reply interface

ReplyClock3355.nativeQ_clip extracts the actual parsed native reply from any accepted original nativeQ and proves the exact tied unary degree, economical clipping equality at base F.length+1, and both degree and elapsed smaller than the actual original clock. No recoding of the full Q receipt is claimed: reconstruction of a clock alone was established above. Final pinned Lean 4.26 check count: 21 (7 clock, 13 alias, 1 actual reply), all ordinary foundational axioms only, none axiom-free; native controls pass. The final successful ReplyClock run exited zero; its log keeps its single output line, discarding stale failed-run tail from the sequential draft.
