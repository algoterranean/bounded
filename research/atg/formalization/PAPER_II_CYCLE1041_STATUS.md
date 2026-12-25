# Cycle1041: mathematical source-model adequacy and finite prefix clocks

Seven new modules, 63 kernel-checked Lean theorems, total Paper II 766.
All checked with pinned Lean 4.26.0; SourceLCC additionally uses pinned
Mathlib and prior DynamicClock. Every theorem's axioms explicitly audited
in matching PAPER_II_*_AXIOMS.txt files: only core propext,
Classical.choice and Quot.sound; no custom axioms, errors, warnings,
or placeholders.

- **DynamicAmortized (4):** every paired runtime rewind is charged to
  the previously advanced unary-index potential; verifyTime ≤3|F|+5,
  complete actual normalized positive routine ≤4t+3|F|+12. No dependence
  on witness length for raw-verifier elapsed once its actual head is at origin.
- **SourceModel (9):** a standard source representative is specified by
  an actual legal native two-work-tape append-output source table and a
  true fixed polynomial stopping bound. Executable firstTerminal search
  returns exact least terminal time and true emitted output. Source state
  and output are independent of the supplied trace horizon (provided it
  is ≥ actual elapsed); actual_sourceRun supplies genuine first-terminal
  source history at such a horizon even if the declared polynomial
  source clock was larger. Output length ≤elapsed.
- **FiniteFairIndices (11):** concrete ordered-pair enumeration by
  increasing square shells, exactly n² prefix entries, precisely
  (i,j) with i,j<n, actual list nesting by literal prefix, eventual
  inclusion of every pair and both required candidate indices.
  This is mathematical enumeration of indices, not asserted execution
  of a fair native clocked-source-description producer.
  Finite sum of individual polynomial budgets has fixed additive
  coefficient and maximum exponent envelope.
- **SourceStageAdequacy (20):** sourceSpec reports generator true output
  and verifier true polarity from actual routine semantics/time, no
  output or time oracle. Real g/h readiness holds whenever a stage's
  actual selected horizon reaches its own elapsed budget; a stable
  negative report shape suffices to choose finite-list horizon
  consistently. The whole list is physically visited-ready when the
  actual arbitrary negative checker is ready on invoked branches
  (and only those), not by assuming g/h readiness.
- **SourcePrefixBudget (8):** each fixed standard finite candidate
  list has a concrete polynomial bound for its actual visited elapsed,
  combining true source generator/witness stopping bounds, the linear
  verifier timing, represented query length bound, and explicit negative
  source budget. Actual selected horizon has that fixed polynomial
  bound. Coefficients/exponents need not be uniform in list index.
- **SourceLCC (5), actual_source_lcc:** derives actual ordinary-capped
  first-terminal histories for the *entire emitted variable list* in
  the coordinate ultrafilter sense, given actual native polynomial
  source representatives; LCC; U-unbounded parameter lengths; fair
  square-prefix inclusion schedule; and true negative-checker
  semantics/readiness/time at the invoked branch. The source g/h actual
  output/positive verifier semantics, g/h readiness, fixed-prefix
  polynomial time and cap are all derived rather than assumed. After
  the first successful fixed prefix, the variable list's actual
  visited bound equals that fixed prefix's bound. One ordinary
  represented degree |x|+2 dominates every fixed polynomial prefix
  (not a query-specific engineered clock). Emitted code is independent
  of the query and of the supplied coordinate reports.
- **CanonicalRecords (6), canonical_extract:** under a supplied finite
  simulation horizon B containing an actual genuine terminal t, the
  explicit bounded least-terminal extractor finds exactly t at the
  larger physical horizon. Its canonical trace rows equal the actual
  supplied checked rows. Explicit canonical packTrace and capped
  packClock functions pass the exact checkers. This is an executable
  standard finite constructor, not an abstract existential choice.

**Remaining exact manuscript gap:** source-model coordinate theorem is
not yet the actual full named FP arithmetic hull model. Need the
ordinary FP-to-two-tape-native program adequacy (reverse simulation),
a real fair source-description producer with actual clocked syntax
including negative R, uniform FP closure of constructor/data/record
operations in the chosen named hull, and actual target proof-theory
translations. The arbitrary negative relation R still has explicit
native correctness/readiness/runtime assumptions in SourceLCC. No
automatic equivalence to all ordinary FP, unconditional conventional
P≠NP independence, or full paper completion is claimed. All new work is
mathematical finite index/length/resource/adequacy reasoning; no duplicate
runtime verifier implementation.
