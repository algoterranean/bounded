# Z3411 — exact search prefix transport across a one-row patch

Actual historical search-mode chronology in arbitrary arithmetic models of
literal PA. D3404 supplies SearchKeep3404, i.e. rank header equality and
every represented bit of every non-target row unchanged. We prove:

- SearchReadKeep3411 (7 principal checks): extract SearchSame3404 for
  a non-target row, preserve its full sShape, actual input/work scan
  and both cell bits; preserve next-state relation with same rank
  table bits, input move, both work tape writes/carry/movement, output
  length with silent/emit case and all previously emitted payload bits.
- SearchStepKeep3411 (2): exact sLive transfer from two same-row
  field equalities and rank equality, then `searchStepKeep3411` full
  historical sStep for any i<T with i and succ i both non-target.
  Live branch uses original step requirements and code action bits;
  terminal branch preserves the entire physical row's frozen bits
  using exact raw row offsets, not only semantic selected fields.
- SearchInitKeep3411 (2): exact interpretation of the literal
  dynInitial .search checker, including both work heads and both blank
  work-cell bits and output length0; preserve it as long as row0 is
  non-target.

For a patch at k+1, every older transition i<k has both i and i+1 below
target, and every older shape i≤k is unchanged. These premises therefore
give the exact prior-prefix transport required by ROOT3399's literal
PA induction. Together with Z3403 initial-grid existence and the separate
D3412 actual live-row theorem / D3404 terminal-freeze theorem, this is
the remaining historical prefix transport component. Root's final
assembly is separate; no full trace existence is asserted in this role
alone. Nor does this prove W_e phase correctness, a polynomial runtime,
SAT computation correctness or P vs NP independence.

Native controls use 80 actual serialized and parsed two-work search
machines, arbitrary random suffix grid data and actual native Machine.step
on decoded prefix frames. For each incremental target row, compare every
non-target bit and verify all old prefix rows and transitions again, then
verify the new current step. 634 patches (314 live, 320 freeze), 501,288
preserved non-target field bits and 5,346 decoded prefix transition
comparisons. These standard finite controls are separate from the
arbitrary-model Lean proofs.

Pinned Lean 4.26.0: 11 new principal prints across three modules, zero
axiom-free, standard Lean axioms only, no sorryAx/errors. Replay script
fresh-compiles exactly these source modules in a temporary directory
using the retained checked historical/research dependencies and executes
native controls. Source/log manifest and local object hashes separate.
