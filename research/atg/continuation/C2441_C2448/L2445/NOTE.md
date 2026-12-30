# L2445 — Direct historical Cook tableau and actual IO-US model bridge

## Actual IO-US source bridge (6 checked theorems)

The archive dependencies have now compiled and the formerly unreplayed
L2421 core and model proofs were corrected and kernel-checked against
the actual historical native archive:
* IOUSNativeCore2445.lean: canonical_tail_unsat, source_ambient_agreement,
  exists_source_ambient_agreement. These use the exact native mask,
  actual fixed lane predicate/receipt, standard global eventual verifier
  compatibility, and same-U indexed coverage. IO-US turns each fixed
  accepted negative lane into actual ambient UNSAT outside finitely many
  unary coordinates; same-U native HullSAT equals ambient raw SAT on every
  represented raw input.
* IOUSLiteral2445.lean: literal_of_canonical transfers canonical LCC to
  the actual unchecked-at-other-lanes literal certificate checker on
  exactly the same U, using actual global receipt safety and canonical
  gate soundness. No second independently chosen ultrafilter.
* IOUSActualModel2445.lean: candidate_model_ambient and
  actual_ious_model_ambient instantiate the physical old controller,
  retaining native TypedTotal, V0 satisfaction, all source routines and
  the exact ambient HullSAT agreement. These are not abstract model
  assumptions. The actual model theorem is available under
  ATG.PaperII.IOUSNative2421.actual_ious_model_ambient.

The additional OU Native Tail replay file is a duplicate extraction of
the first core theorem, not counted as another result. All six actual
new archive declarations use standard axioms only (propext,
Classical.choice, Quot.sound); OLeans are outside research source in
.replication/seven-2417/l2445. The exact L2421 strict Cook projection
adapter was independently replayed by A2446, but the concrete formed
Cook query compiler still needs completion; positive S2/T2 membership
does not yet follow from the checked native controller alone.

## Direct historical tableau alternative (49 checked declarations)

The direct tableau avoids the need for a general unknown compiler of
the existing Paper IV variable-index circuit DAG. Actual variables:
chart at 0 (true); d original padded little-endian certificate bits at
1..d; and time-major one-hot relative zipper configuration bits.
For a fixed machine with n running states, field count F = n+6+8B
and port count K = n+17, where B = input bit length + paid time + 1.
State has n+2 bits (including two halt states), head has four bits,
left and right each have B slots of four symbol bits. Missing slots are
actual blanks; no auxiliary gate variables or arbitrary row history.

* FormedConcat2445.lean (4): actual formed accumulator loop emits an
  entire variable-length row stream; cap proof guarantees no notation
  recursion truncation. Uses A2438's checked mark-preserving appendT.
* FormedLiteral2445.lean (7): formed physical historical literal and
  fixed finite clause template encoders. Name+1 actual unary strokes
  emitted under a paid bit-length bound, exact sign and punctuation.
  This is the actual intrinsic Code/Term grammar, not assumed WRep.
* LocalTruthTable2445.lean (5): complete list of fixed masks and exact
  local truth-table CNF. Every local rule uses 2^K clauses of K+1
  historical literals; port aliasing is allowed and does not break
  soundness or completeness.
* LocalTableau2445.lean (13): exact generic local-program tableau,
  deterministic row forcing, forward valuation (chart and witness prefix
  retained), whole-tableau satisfiability, actual parser width and raw
  parser sound/complete. Highest-variable tautology adds no variable.
* TMLocal2445.lean (20): actual local machine's port layout, all
  state/head/old/front/pop/push port identity theorems; dispatch is exact
  on actual running and halted machine states. Per-field actual local
  action equals physical next-state/head/left/right operations including
  blank at the paid boundary. localStep_exact verifies the entire
  constructed finite truth function against the literal PNP TM step
  on every actual padded configuration.

G2444 supplies actual formed valuation word and projection, and its
ValuationBridge matches the time-major layout. Thus the remaining
concrete step is to implement the one-bit initialization function from
fixed SD input and unknown certificate prefix, and to supply formed
finite arithmetic selectors for the local clause rows (addresses and
pattern signs), then use FormedLiteral and FormedConcat on the actual
polynomial clause count. The direct local transition semantics are
now checked, rather than assumed. The query generator as a fully
formed code and FixedCook are NOT yet checked. No claim that all seven
endpoints have been formalized.

No archive modifications, commits or pushes.
