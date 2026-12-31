# D3412 — actual arbitrary-PA search live successor

The checked endpoint **searchLive3412** takes the genuine literal
SearchPrefix3399 history W at any internal i<T, an actual selected live
state s<q and its real physical state bit. In every model satisfying the
literal PA axioms, it constructs a numeric marked V of exactly the old
full searchArea length, with actual rank header and all physical rows
except i+1 unchanged, actual next row satisfying sShape, historical
staticFormula.search still valid, and the genuine historical sStep at i.
Its conclusion is the same as searchFreeze3404. This is not an assumed
semantic transition operator: selected command comes from the real
historical static code and current physical row via SearchPlan3407;
the new row is obtained by actual PA numerical comprehension from
packSearchFields3404, together with the exact input moves, writes,
rank-address selection and output trit. It includes both actual work
tapes and full output length and payload.

Details:
* plansTwo3412 turns the actual two work-witness plans into three
  paid beta arrays (old head, new head, write). It uses the existing
  arbitrary-model betaFive3245 construction with harmless unused
  entries, not an external array assumed to be represented.
* packedWrite3412 reconstructs a genuine pairAtI trit from both
  bits of the actual written cell (0/1/2 cases). packedUnchanged3412
  proves both actual cell-bit equalities outside the written head.
* packedWorkShape3412 and packedNextWork3412 establish actual two
  work head/tape shape and next-work semantics from the paid plan,
  packed row and all prior field preservation. searchReadKeep3412
  transfers actual trit reads at the old row.
* searchLive3412 combines the genuine rank/state/input and work
  plan, actual packed fields, exact old row transfer and
  outPackedStep3407. The output length and all previous payload bits
  are retained or extended exactly according to the selected physical
  trit (silent/emit false/emit true). The shape includes unused output
  cells zero, head and output length ≤i+1 and internal bound T.

Combined with the independently checked terminal freeze, and Z3403
initial physical grid, this discharges the actual local grid construction
part of ROOT3399.searchPrefixTotal. At this role's scope, preserving all
earlier step and init predicates is the separate transport responsibility
of Z3411; ROOT integrates the global induction. We do NOT claim that this
by itself proves a complete first terminal search witness run, selected
W_e correctness, the runtime bound, O positive fast equivalence to
ordinary D, or independence/unprovability in PA/PV.

Native controls independently serialize and parse 180 actual
two-work search codes, including nontrivial scan-dependent destinations,
stage revisits, both native terminal states, all trit actions, and
actual left/right clamp. Compare actual selected native row ordinal
36s+9a+3w0+w1 and predicted physical state/input/two work heads and
tape writes/output with actual machine steps; reconstruct real cell
bits and output lane from the paid field rules. 1,050 live and 3,085
frozen positions, 131,535 work/output bit checks; silent/emit0/emit1
counts 352/341/357, terminal signs 84/87, left clamp398, input right
clamp14. These are deterministic finite controls, not an arbitrary-
model proof or whole-machine witness verification.

Verification: four modules, seven principal Lean declarations, 0 free,
ordinary foundational axioms only, no sorryAx. Pinned Lean4.26.0.
Replay at repo root:
`bash research/atg/continuation/C3409_C3416/D3412/replay.sh TwoPlans3412 PackedCells3412 WorkBody3412 SearchLive3412`
using retained prior checked archive/role and Mathlib objects.
`python research/atg/continuation/C3409_C3416/D3412/controls.py`
produces sealed controls.log.
