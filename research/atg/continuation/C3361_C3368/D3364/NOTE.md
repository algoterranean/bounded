# D3364 — actual literal rectangular QueryKernel dispatcher

Building on D3348's explicitly indexed actual physical compiler and D3356's literal PA arithmetic, this cycle writes the full finite-phase **literal first-order PA formula generator**, not a generic FP oracle or a BFS of target labels.

## Actual formula

Dispatcher3364.lean defines oldDispatch3364. The 27 old tag blocks use the exact D3348 oldBlocks order, with literal affine state addresses and fixed finite slots. Three side flags represent the query left sentinel/data/right sentinel, exactly interpreting identical physical trit2 sentinels. All read, rewind, append, skip, choose, write, move, set and finish phases are present. For each phase and fixed finite slot and physical trits w,v, the formula describes the actual destination ordinal and all six physical actions. Original read-only input move is always stay and output none; scratch write, marker scan, query-data motion, and cleanup match the query kernel. Invalid queried-side trit rejects.

- Read phases reference the exact partial-trit accumulator and bounded skip counters.
- Choose computes the actual originating source row r=972*p+243*a+slot from the virtual input symbol a as in D3356. No source action deduplication.
- whigh/wlow/wmark query actual original source action field using literal sourceGuard; finite branches 0/1/2 choose physical writes or move. Finish queries actual source input move and uses the actual rank-backed destination guard. Source destination z is constrained by literal sourceDestD3356, not an unconstrained parameter.
- Actual arrival and cleanup phases are separate formula constructors; physical query head rewind and scratch erase preserve the original read-only input and output as in D3340.

oldRowCase3364, arrivalRowCase3364, cleanupRowCase3364 attach exact literal current-state ordinal, parameter bound, physical scan equality and guarded output formula. literalCoreRow3364 is the finite disjunction generated over fixed external tags/slots and scans, **not** an enumeration through q source states or 972q source rows. Variables [d,wr0,wr1,inputMove,move0,move1,out,p,q,b,E,R,z,x,w,v], with arbitrary internal parameter p and destination z, source fields and rank. The row relation remains first-order syntax, not an external callable.

Lean checks compositional actual PA model semantics of the output formula (outExact3364), literal source action guard (sourceGuardExact3364), three-way action disjunction (branchActionExact3364), finite formula disjunction (disjRowsExact3364) and source destination guard after actual substitution (sourceDestGuardExact3364). All five principal checks clean. These semantic equivalences concern concrete generated syntax in arbitrary ModelsPA, not a theorem yet establishing the full dispatcher is uniquely total and range-valid for every internal current state. D3356 gives the actual block coverage/unique offset and source row totality needed for that next proof.

## Existential closure

ClosedRow3364 defines coreRowD3364 = existential closure of literalCoreRow3364 over internal provenance p and source destination z, with visible variables [d,wr0,wr1,inputMove,move0,move1,out,q,b,E,R,x,w,v]. The checked generic closeFormulaExact3364 proves exact model semantics of this binder/renaming operation for any DFormula; it applies to the literal core relation without forcing kernel elaboration to expand its huge finite disjunction. One additional clean principal check, total six. No claim of full row-totality from existential closure.

## Native-output fixture design

native_inputs.py generates the actual D3348 IndexedKernel rows for q=3 from physical historical source code and exact parsed row action fields. It records 972 old-core and 72 outer-phase comparisons. NativeControl3364.lean extracts the seven output terms from the **actual generated DFormula AST**, selecting source action and destination category independently from the physical parsed row, and evaluates those PATerms on standard parameters. This is an output-term check on sampled ordinal/scan cases, not a complete decision procedure for quantified PA truth. NativeFixtures3364.lean is generated from these fixtures, not a separately authored transition algorithm. Actual Lean evaluation returned **(972, 0, 72, 0)**: all 1,044 expected rows match, zero failures. The guard selecting a branch uses independently parsed original row values; separate formula-semantic lemmas establish those guards in PA.

Replay from repo root: `python research/atg/continuation/C3361_C3368/D3364/native_inputs.py` then `bash research/atg/continuation/C3361_C3368/D3364/replay.sh Dispatcher3364 NativeControl3364 NativeFixtures3364 ClosedRow3364`.

No PA internal full code-word construction or physical arbitrary-internal trace theorem, and no new independence result. Critical next step: prove the literal finite case dispatcher covers every internal current-state/scan tuple, gives unique destination/action outputs in the actual target ranges, then use A3353/A3361 rank/packing to produce the actual marked search code. Physical simulation and timing induction remain separately necessary.
