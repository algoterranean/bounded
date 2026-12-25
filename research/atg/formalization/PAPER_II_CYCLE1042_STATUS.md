# Paper II — Cycle 1042 mathematical source/model adequacy

New checked theorem declarations: **52** (this Paper II owner track now 818).
Pinned Lean 4.26.0, Mathlib pinned project where transitive DynamicClock
uses Mathlib. All seven sources compiled, all named theorem axiom checks
clean (only core propext, Classical.choice, Quot.sound as applicable);
no placeholders, sorryAx, errors, or warnings in frozen sources. Exact
source hash/count matrix:

| Source | Theorems | Lines | SHA-256 |
|---|---:|---:|---|
| PaperIICanonicalBounded.lean | 6 | 80 | 2300e91bc3760743253d4256700cb08797ffaf22657a29dab0d58725a21124b1 |
| PaperIISourceCodeBudget.lean | 5 | 109 | e1e75cab93e33077c1ea5433c538704952f053cbe8c4294d7636ea5da0941948 |
| PaperIISourceBoundedLCC.lean | 1 | 117 | 3defe8184c2e0ba92ef92ead301d1773e789f9bdc471d393b4eac0c3c79d9ebe |
| PaperIISaturatedSourceHull.lean | 10 | 199 | 4013e9d4024f91afd0c44726039c57b600a43c0ad41356ce58ab7a86c4fd3561 |
| PaperIISourceQuotient.lean | 10 | 167 | 4c3a3466e2928ed59e097bc73f3a03d630731fa45cda39a9a4abbf2c8ea9c7a3 |
| PaperIISourceNecessity.lean | 6 | 148 | 539af69417172ec986adede8c11a91689cb02b0c5d1aa31c96ac93b9551113ad |
| PaperIISourceSizeEnvelope.lean | 14 | 113 | 1a6f6b2835d5387ea853fd2d76fb5a4dcf105a756438dacad23cf09e1c9612ac |

Corresponding PAPER_II_*_AXIOMS.txt records every theorem.

## Exact manuscript thm:lcc advances

1. **CanonicalBounded:** bounded least-terminal search always emits a
   tally <= supplied B even off successful domain. Canonical checked
   trace size <= 21(|marked A|+|marked F|+B+4)^2; the capped clock
   constructor's actual length is exactly (d+1)(t+1)+1, so bounded by
   (d+1)(B+1)+1, irrespective of whether terminal or cap holds. On a
   genuine terminal success, all canonical witnesses pass exact
   checks and give the actual polarity. No unbounded search.
2. **SourceCodeBudget:** sourceCode is the literal compiler applied to
   the actual list of source programs and x, independent of query,
   output, reported time and verdict. It is legal. If L is the sum of
   marked literal g/h source code lengths and specialized negative
   decision code lengths over the list, its true number of states is
   <= B = 1+(|x|+Q+39)L (Q is the constant dynamic V state count).
   Its actual marked code length is <= B+2+972 B(B+24).
   No high-degree candidate execution during this synthesis.
   This measures the actual supplied finite list; the specialized
   negative code descriptor size and fair producer still require an
   adequate constructor to guarantee L is polynomial.
3. **SourceBoundedLCC:** strengthens prior actual_source_lcc by retaining
   *fixed standard C,D* and elapsed <= C(|x|+2)^D on a U-large set, for
   genuine packed first terminal of the actual whole variable-list code.
   This bound is chosen per represented query, not the elapsed of the
   enormous full variable list outside the success event.
4. **SaturatedSourceHull:** mathematically defined U-equivalence classes
   of functions; Represented means some actual native source Routine
   has the same word U-largely, also representing numbers by unary
   strings. Internal SAT is existential over that exact represented
   word class. Coverage and compatibility yield actual terminal
   polarity on the coordinate model. canonical_source chooses actual
   boundedTime/traceAt/clockAt functions of the shared sourceCode, one
   fixed polynomial simulation bound per represented query (not a
   full-list unbounded tally), and ordinary d=|x|+2.
   saturated_total supplies actual common code/degree and represented
   canonical witnesses, including arbitrary U-equivalent represented
   inputs, given the concrete CanonicalClosure interface. No output
   or terminal truth is assumed by that closure; the closure requires
   inclusion of the explicit bounded constructors in the source
   representative class, plus mutual generator/witness enumeration
   coverage.
5. **SourceQuotient:** actual Setoid and Lean Quotient of represented
   words, unary numbers, and native code representatives. Exact
   congruence for native validity, degree positivity, witness checker
   and full actual first-terminal/clock/verdict predicate; QSat iff
   exists actual represented verifying word class. quotient_source_total
   proves the conventional native totality predicate on these
   quotients from the explicit source/negative/fair/closure premises.
   Not a full first-order CN language interpretation: code class is a
   separate sort of actual code representatives, raw words are
   marker-stripped data and all checkers affix the physical marker.
   The shared code is valid; no unverified conversion of invalid code
   words to actual Code objects is required.
6. **SourceNecessity:** converse of coordinate argument.
   The literal certificate encodes unary elapsed t with an actual
   nested self-delimiting pair of existing packed trace and clock;
   exact length 2t+2|z|+|w|+4. The explicit Boolean negativeCheck uses
   actual bounded canonical run rows through supplied unary t, the
   actual packed trace and clock checkers, live strict prefix, and
   actual NO last state. It is exact on properly encoded certificates;
   any accepted arbitrary word implies such a genuine NO terminal.
   Actual YES and NO first terminals for same legal code/input are
   disjoint by boundedTime_exact at the common max horizon.
   hull_necessity: HullTotal plus mutual represented enumeration
   coverage and actual finite certificate packing closure entails
   LCC with the SINGLE derived negative relation depending on
   the fixed represented A,d and supplied F,c. On a positive
   represented key, opposite certificate would contradict genuine
   terminal uniqueness; on a negative key, genuinely supplied
   terminal certificate packs to a represented negative witness.
   This is a finite mathematical checker on supplied standard data,
   not a new runtime verifier or a claim of proved FP compilation.
7. **SourceSizeEnvelope:** mathematical closure of explicit polynomial
   bounds under sum/product/square; actual source query output length,
   code, unary elapsed, canonical trace, capped clock, negative packed
   certificate all have GLOBAL fixed polynomial output-length bounds
   (code/trace/certificate use the literal-list polynomial size premise).
   No U-large off-domain truncation fiction. Size bound alone is not
   a polynomial *time* implementation.

## Remaining exact gap

The completed argument is a **predicate-level actual coordinate and
quotient adequacy theorem**. It does not instantiate the original
bounded-arithmetic endpoint model or prove its axioms. To close the full
manuscript theorem: ordinary FP to/from native two-tape source routine
adequacy, an actual fair producer with polynomial literal list budget
including the specialized dynamic negative checker, and ordinary FP
implementation/representation of the specific code, unary degree,
bounded tally, packed trace, packed clock and pair constructors in
CanonicalClosure, and first-order TV0/PV1 arithmetic model semantics
and adequacy for the precise native bounded checker formulas. The
actual R dynamics/readiness and polynomial runtime remain explicit
premises (as requested, no duplicate runtime verifier implementation
or new previously rejected activity). Polynomial output size is not
runtime analysis. No unconditional P!=NP independence or claim of
full paper completion.
