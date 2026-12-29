# A2462 — physical BRCP data checker native components

Three kernel-verified modules:

- LegalOnly.lean: literal historical RawParser.parse legality is an unrestricted native BRep, including marker validity and exact grammar on every raw word. Uses independent archived DFA grammar theorem and literal marker comparison.
- NativePack2462.lean: actual native guarded recurrence performs filter/map of any length-nonincreasing represented map and represented Boolean predicate on an encoded raw list. Counter is decremented, the exact selected list field is fetched, and a marked pair prepended. Proves exact state recurrence, explicit polynomial length cap, total native WRep, and legal-generator filter for every raw input including malformed encodings. It preserves original field content and trailing false bits.
- NativeRows2462.lean: actual native bounded table compiler, exact universal row test, native row shape and full pack syntax flag. Tests every actual list entry, excluding the sentinel index. These component proofs contain no additional representation premise.

Eight printed axiom reports: only [propext, Classical.choice, Quot.sound] where applicable. No sorryAx, no custom axioms. Exact pack decoder semantic identities are G2460; joint residual native renderer L. Even an exact fixed pair checker alone does not eliminate the separate dynamic runtime BodyContract or finish I3/U2.

No push.

Addenda:
- PaidClock2462.lean closes the historical dynamic paid-clock test: actual native BRep recognizing t=b^d on explicitly unary triples [b,t,d] for b≥1, by capped-clock comparison at t+1; this avoids pretending arbitrary variable exponentiation has a fixed polynomial-length output bound. Three clean printed axiom checks.
- UnaryNative2462.lean discharges the actual unary binary formed term → native WRep adapter under marker-preserving input. The original physical word, including any trailing false, is fed through the one-slot CN environment as its full marked bit string. One clean printed axiom check.
