# Paper II, Cycle 1039: actual normalized dynamic g/h source generation

Three new modules, 67 new pinned Lean 4.26.0 theorems, cumulative
Paper II 642. Exact axiom outputs in PAPER_II_NORMALIZED_{SEARCH,CLEANUP,FAIR}_AXIOMS.txt.
Every new theorem has explicit axiom audit, only propext,
Classical.choice and Quot.sound. No errors, warnings, custom axioms,
placeholders or assumed cleanup histories.

## Actual two-tape native generator to five-tape native controller

`PaperIINormalizedSearch.lean` (27 theorems) and
`PaperIINormalizedCleanup.lean` (31 theorems).

The input x is fixed in the constructed state-product code, not
evaluated at compile time. For any genuine legal two-work-tape native
search program C with actual first terminal after t steps on x, compile
one five-work-tape decision table with q=C.q*(|x|+2)+6 live states.
The search source's read-only input head is a control coordinate,
physical query F is ignored while the generator executes, and source
work tapes are literal real work tapes 2 and 3. Every actual source
append action becomes an actual write/advance on physical tape 1.
No source output or verdict is supplied to the code constructor.
A unary timer on tape 4 is created by a genuine marker setup and
increased by every actual simulated source step. Tape 0 stays blank.

- `actual_translate`, `apply_translate`, `step_sim`,
  `setup_step`, `sim_runs`, `origin_sim` prove literal source row,
  exact source-written bits and source scratch/timer progress through
  the true source first terminal.
- `rewind_step`, `sweep_step`, `back_step` and exact boundary steps
  prove the native physical cleanup loop. The unary timer drives
  t genuine left steps to put all relevant heads at origin, a
  t+1-cell genuine right sweep erasing the two source scratch tapes,
  a physical turn and reverse sweep to erase the unary timer/marker.
  Actual source work beyond t is blank by a separate true-origin
  unit-motion induction `search_blank`; it is not an assumption on
  source scratch layout.
- `cleanup_from_source`, `normalized_ready` prove genuine complete
  physical normalization: for any native first-terminal source
  computation on x at t<T, the generated machine on every actual
  physical query F has true initial origin, genuine first terminal
  after exactly 4t+7 steps, the complete actual appended output on
  tape 1, all other physical work tapes blank, all heads including
  input head at original sentinels/origins. This discharges the
  generator-side output-layout contract for arbitrary terminating
  actual two-tape native search routines, rather than only literal
  generators or pre-normalized source routines. It provides exactly
  `GeneratedList.ready` for real dynamic G/h outputs.
- `code_word_size`: actual full native marked serialization has
  polynomial size in source state count and literal input length,
  independent of actual source runtime exponent.

## Actual bounded fair description→normalized generator code list

`PaperIINormalizedFair.lean` (9 theorems). Parse complete legal marked
search source descriptions from a real append-only native producer,
specialize each with the above normalized generator code, and preserve
every truly emitted complete fixed prefix as budget increases. If the
producer is run for m actual steps, aggregate live states are bounded
by B=m(|x|+8); total actual marked serialization length
≤3B+972B(B+24). Runtime source computations are delayed to the actual
query, not attempted with the descriptor production budget. The proof
permits variable-length lists and arbitrary fixed source runtime exponents.
No claim that an arbitrary producer is automatically fair: the preceding
fair-prefix lemma is conditional on actual emission.

## Remaining exact Paper II LCC theorem gap

The current theorem gives actual normalized g/h *program* output on
demand once the ordinary routines are represented as genuine two-tape
native search source descriptions. It does not itself prove the
standard class FP equivalent to such source descriptions or build
a single fair producer of all clocked sources. The next bottleneck is
the real positive checker consuming runtime-generated arbitrary-length
assignment on tape 1 (rather than the prior source-size-specific literal
compiler); the arbitrary negative-checker R requires actual dynamic
tuple/data assembly and source simulation. The uniform fair-program
enumerator, exact FP constructor/packed record closure in the named
finite-parameter hull and proof-theoretic correspondence remain open.
No P≠NP-only independence or whole Paper II theorem completion claimed.
