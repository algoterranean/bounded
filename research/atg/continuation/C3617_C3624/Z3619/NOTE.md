# Z3619 — exact original fixed-O source-state block

This cycle decomposes the unverified Z3611 draft. Actual original raw
five-work machine, same physical history W and exact original historical
source code, expanded code with represented destination/offset tables.
All theorem statements quantify arbitrary literal PA models.

* BlockElapsed3619 (1): a real 36-row block's skipChainPos after the
  selector step exactly equals start+(k+1)+offset(36k+36). Uses actual
  offset recurrence and skip-chain translation, not an assumed amount.
* BlockIndex3619 (3): sourceAt(36k,36)=36(k+1); for k<q, every j<36
  indexes an actual source row <36q; uniform paid intermediate bound
  follows from monotonicity of actual represented offsets and final cap.
* OneBlock3619 (1): actualOneBlock3619 is the real original
  statecheck229→statecheck229 across a full historical block. It uses
  actual source row layout from raw code, actual selector, and all 36
  physical row skips (each internal unary destination already handled
  by literal PA induction). Exact elapsed coordinate and both head
  positions, same W, all cell content and input pointer unchanged.
  It needs actual initial Frame3378 at k, source state unary bit1 at
  this coordinate, actual legal source static rows, represented
  offsets/payload and raw certificates, and paid endpoint.

Native controls compare original 2-work source Machine.step against
actual original five-work Full physical execution: 45 traces, 150 live
source macros, 97 complete state blocks, 621 target rows, 162123
physical transitions; compare exact source state unary tape, source
heads/work/input/output, expanded code payload, clock spend and exact
elapsed clock/skip/selected/rewind segments. No terminal verifier or
global outer candidate-stage theorem inferred. Native controls do not
by themselves establish arbitrary-model source history correspondence.

The current verified scope is determined by the manifest and the
following additions.

* BlockInduct3619 (1): blockInternalInduct3619 proves the internally
  arbitrary k recurrence in the actual numeric history using literal
  blockGuardD3611 and expanded_induction. The step hypothesis is exact
  same-W Frame3378 at consecutive beta offset coordinates; the initial
  heads and beta zero-offset are explicit. This checked generic
  recurrence is now available for actualOneBlock3619 specialization.

* BlockRun3619 (1): actualBlockRun3619 discharges the generic induction
  successor by actualOneBlock3619. The actual input starts state229,
  with code head1, state head S+1 and N unary state ones. For arbitrary
  internal N≤q and a single paid final endpoint, returns state229 at
  start+N+offset(36N), code head 1+offset(36N), state head S+1+N.
  All cells and input preserved within the same actual physical W,
  with no abstract body-provider or local layout assumption.
  This is the completed actual arbitrary internal state-block run.

* TargetSelect3619 (1): actualTargetSelect3619 reads the actual zero
  unary terminator, then uses the actual input and source work trits to
  execute target index 9a+3w0+w1 (including zero). It reaches real
  selectedTag234 at the exact original expanded row address
  1+offset(36k+idx), with exact skip-chain time from the real selector,
  retaining all prior cells, other heads, and state head.

* ClockBlock3619 (1): actualClockBlock3619 composes actual START182
  clock tick, then arbitrary internal N source-state blocks, preserving
  actual code payload and original input/work/output. At exact
  tickTime(start,consumed)+N+offset(36N), actual state229, source state
  head S+1+N, code head 1+offset(36N); only the live clock slot x is
  consumed (spentClockV3579). Actual source state N≤q, legal raw code,
  true expanded payload/offset table, original raw row certificates and
  paid actual history are the explicit hypotheses. No local block
  provider or hypothetical future execution assumption.

The complete literal PA interpreter macro now has checked clock/block
selection, target selection, selected row write (Z3603), and live rewind
(Z3611) components. Still to derive action movement witnesses directly
from actual source firstRecord and combine components into a single
whole-macro invariant, then actual source-history induction and signed
output/readback/verification. No unconditional computational separation
or completed ordinary D implication follows yet.

* SourceAction3619 (1): actualActionValue3619 ties each actual
  historical selected expanded action pair to the original source
  sAction pairAtI value: decoded 2*hi+lo≤2, exact pairAtI and uniqueness
  for every genuine row and action index j<6. This provides the next
  exact source-action adapter, not yet the movement history correspondence.

Final verified scope: 10 principal Lean axiom checks, 0 axiom-free,
normal axioms only; all physical-control fixtures passed. Eight checked
modules in manifest; all checked object hashes recorded separately.
