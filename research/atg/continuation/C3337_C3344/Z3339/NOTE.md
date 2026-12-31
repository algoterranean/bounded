# Z3339 — arbitrary PA prefix construction by actual unit emission

Objective: extend Z3331's actual physical signed-unit append to arbitrary internally represented prefix length. An ordinary SAT decision source can then ask zero-child queries for the existing greedy witness argument; no abstract or alternate SAT syntax. No BRCP/PaidEscape.

## Exact invariant and scope

For historical raw marked CNF F with N>0 tokens, valid grammar and actual retained maximum name cap, fix an arbitrary represented candidate prefix word p. At stage j≤cap+1 maintain a represented marked physical word W with T tokens, where

    N ≤ T ≤ N+j(cap+5);

W has actual GlobalRawGrammar, same exact max name cap, and for every represented assignment a,

    actual Check(rawCheckD,W,a)
        iff actual Check(rawCheckD,F,a) and ∀i<j, bit(a,i)↔bit(p,i).

The invariant never demands satisfiability of W. A greedy zero-child query can be negative even when the earlier prefix has a witness. The empty original CNF has width zero and needs no query; here N>0 and the original max name exists. The source p need only have the desired actual represented bits. The constructed query is obtained in each successor by the exact physical Z3331 signed-unit emitter, with the actual original width preserved. The invariant's conclusion asserts grammar, width, semantic equivalence, and size, not uniqueness of the final query word among all equivalent formulas; actual fixed finite-table loop and its step-cost proof remain separate.

The RawBridge section of AllPrefix3339 links actual literal rawCheckD / raw-valid syntax to GlobalRawVerifier/Grammar on nonempty marked inputs with exact token count. The PrefixParts section supplies literal arithmetic head/valid/max-name/check/bit-agreement subformulas, the LoopSyntax section the literal universal per-assignment invariant and induction formula. The final PrefixLoop section performs the literal internal induction with the actual physical emitter and raw append transport. At each step n=j≤cap, add precisely j+5 tokens, same max cap by actual name union; all clauses/owners certified by Z3331. The semantic bit relation splits for j+1 by actual PA order cases. Bound for raw sizes: marker length is 3T+1, hence ≤3[N+j(cap+5)]+1. By actual historical unary name bound cap<3N and j≤cap+1≤3N, this is at most cubic in original marked raw size plus 2 (external arithmetic comparison unless separately printed below). The earlier Z3323 finite bound is exact and already checked.

No claim of native fixed machine W_e compiler or exact elapsed-time proof, no PA D↔PosFast final theorem, and no new independence premise. Actual candidate decision program still must be simulated and its answers used on the literal emitted query at every internal step, with final Val validation.

## Native controls

Actual archived raw parser/Val through Z3323; 488 iterated prefix packets, 398 signed unit emissions, 13,640 Val comparisons, 84 UNSAT intermediate packets. Repeated controls include empty clause and skipped names, both signs, actual positive/negative query truth. Earlier Z3323 print rerun is excluded from new counts.

## Final exact proof boundary (verified)

AllPrefix3339.lean compiled successfully, all 16 printed theorem axiom audits clean (0 axiom-free, no sorryAx). This is the sole authoritative source and counted module. In particular prefix_iterate3339 uses literal PA expanded induction and exact physical_emit3331 at every successor; it proves the above internal arbitrary-width packet theorem including actual rawCheckD equivalence, exact head/grammar and same maximum name, and explicit internal token count bound. The raw-check bridge excludes the empty raw formula only, which needs no child query. The intermediate seven-print PrefixLogic3339.lean was independently author-compiled as a safety subset; excluded from final manifest and count to avoid duplicate checks.

Native controls independently reproduced. Replay authoritative combined module with pinned Lean 4.26 and historical PA objects. This establishes represented query existence for every internal prefix, not a fully compiled native machine or literal clock bound.
