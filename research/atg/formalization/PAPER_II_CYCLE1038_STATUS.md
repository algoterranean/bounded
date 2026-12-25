# Paper II, Cycle 1038: real fixed-input native compilation and fair producer

Four new modules (94 theorems, cumulative Paper II count 575), built
with pinned Lean 4.26.0 and previous verified PaperII modules. The four
matching PAPER_II_*_AXIOMS.txt files enumerate every new theorem's axioms,
only propext/Classical.choice/Quot.sound; no warnings/errors, promises,
custom axioms, or placeholders.

## Fixed-input native compiler (28 theorems)

`PaperIIFixedInput.lean` specializes an arbitrary actual legal five-work-tape
native decision table C to a literal virtual read-only input x. It does
not evaluate C(x) while producing the code. The source live state s and
virtual input coordinate h become a physical live state
s*(|x|+2)+h. Both terminal labels are mapped to the new genuine terminal
labels. The current source input symbol is calculated from x in
table construction; the physical queried input stays at the left
sentinel. Each original work action and each of the five actual tapes
is unchanged, and source read-only movement becomes the next product
state. The new code has q(C)*(|x|+2) live states, explicitly enumerated
972 rows per state, a checked serialization, and its size is bounded
by Q+2+972Q(Q+24).

- `actual_translate`, `apply_translate`, `step_sim`, `chain_sim`,
  `runs_sim`, `origin_runs_sim`: exact actual source transition,
  chronological trajectory and first-terminal transfer at the same
  elapsed time (no runtime overhead in native step count).
- `generator_specializes`: actual source routine on x producing
  prescribed two contiguous output work words at the native origin
  gives a real generator ready on every physical queried F, even if
  the source read-only input head finishes elsewhere.
- `checker_specializes`: actual native checker on literal input x
  transfers its true first terminal, polarity, and exact physical
  failed cleanup data. This handles actual R execution on literal
  supplied parameters; it does not compute or insert the result in
  the table constructor.

## Literal source producer and actual candidate (28 theorems)

`PaperIILiteralGenerator.lean` and `PaperIILiteralCandidate.lean`:
- `ready_literal`: literal key data produce a genuine source word on
  work tape one, empty work tape zero, every auxiliary tape blank, all
  heads at origins, actual terminal in 2|key|+1 steps even if key is
  empty, and real q=2|key|+1 code. Source machine is independent of query.
- `stage`: given represented raw key and raw witness, literal negative
  input and actual legal negative source routine, synthesize native
  generator, prior exact literal positive verifier and fixed-input
  negative source routine. Stage code is independent of their reports
  and all verdicts. `stage_ready`, `positive_exact`, `negative_exact`,
  `candidate_exact` prove actual physical readiness and exact
  three-outcome candidate semantics from actual negative source
  history on the invoked branch (not precomputed negative labels).
- `portfolio_states`, `portfolio_legal`, `portfolio_size`,
  `total_budget`: arbitrary variable list of such concrete data has
  additive live-state count and quadratic serialized length in that
  count, bounded by one fixed polynomial in total literal input/source
  state sizes. No common runtime exponent in the candidate routines.

## Genuine bounded fair producer (38 theorems)

`PaperIIFairProducer.lean`:
- `readFrame_exact`, `prefix_committed`, `committed_actual_bounds`:
  exact executable self-delimiting framing (1^{|w|}0w),
  preserving every complete frame and ignoring incomplete suffix.
  Actual native search output is append-only; after m actual steps
  its length and total committed payload length are ≤m.
- `pad_step`, `pad_iterate`, `producer_horizon`:
  padding a finite tape rectangle with physical blanks does not
  change actual earlier chronology. This holds for both native machine
  kinds with legal source code, and solves the changing tape horizon
  issue for m-step description producers.
- `fair_varying_horizon`, `actual_specialized_prefix`: if a real
  producer has output a complete prefix at its t-step horizon, every
  larger n-step actual horizon has that exact committed prefix,
  including after parsing legal native descriptions and state-product
  specialization. This is a verified persistence implication, not a
  proof of existence of a producer enumerating all FP program descriptions.
- `actual_specialized_size`, `actual_specialized_word_size`: a genuine
  m-step native producer's complete legal source descriptions, specialized
  at literal x, have total live-state count ≤ B=m(|x|+2), with total
  marked-code serialization length ≤3B+972B(B+24). No source
  candidate computation is done to achieve the size bound; its
  actual arbitrary fixed polynomial runtime remains at query time.

## Exact remaining LCC manuscript gap

The bounded producer enumerates descriptions, not the actual evaluation
of all FP generators/witness routines. A single fixed-polynomial offline
constructor cannot simply pre-evaluate arbitrary fixed polynomial exponents.
The new state-product compiler avoids that error for source routines on
literal data. For genuine LCC, actual ordinary FP generator and certificate
routines need a normalized native program realization, including candidate
witness generation on demand and an actual raw verifier/negative checker
consuming that dynamically generated candidate. The prior exact positive
compiler applies to a literal represented witness, not yet a dynamic
witness of unknown length. A real systematic fair producer of the
clocked source-program descriptions, exact FP synthesis/record closure in
the named finite-parameter hull, and internal conventional sentence
translation remain required. No P≠NP-only independence, full LCC
formalization or automatic standard-to-native FP equivalence is claimed.
