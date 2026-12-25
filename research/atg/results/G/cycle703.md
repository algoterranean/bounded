# G703 — Actual parser694 support tensors: checked full singleton and exact local projection

This loop executes G695's finite support construction on the actual emitted R694 parser stage, not on a synthetic diagram. The underlying stage remains explicitly **conditional** as regards the four new finder/base/step/bound records; previous reviewed Cycle618 roots remain unchanged. Neither finite Boolean SAT nor the constructed support tensors authenticates these conditional source theorems or proves the cofinal target under P≠NP.

## 1. Whole actual emitted parser stage is Boolean SAT

Input artifacts:
* `experiments/ground_stage/finder694_parser_stage/stage.json`, `stage.cnf`;
* `finder694_parser_manifest.json`, exact stable prefix and conditional source status;
* `finder694_parser_rup.json` for the actual local conclusion atom1020.

Use existing literal solver `solve602.py` with a 35s cap; returned in about one second with a total Boolean assignment to 1061 variables. All 42,776 literal clauses independently accepted; persisted `finder694_parser_stage/g703_model.json` binds exact DIMACS SHA256 `78f334e0502c9a63b471be163e7e65c0faf5383aa7fd362c86566933df330ec1`. This is a SAT witness for the actual **emitted conditional Boolean** ground CNF, not a claimed standard input assignment or model of full bare PV₁. Run independent `check602.py` on that same assignment (symbolic equality quotient, not evaluating c numerically): 45 terms / 28 equivalence classes, 43 distinct function keys, 6 relation keys, 20 checked formula gates, all 24 roots true (21 pv_instance, 2 type_exclusion, 1 type_valid). Again conditional provenance label unchanged.

## 2. Actual G695 conservative binary normalization and singleton tensors

`experiments/ground_stage/support703.py` verifies raw stage/DIMACS/model binding, exact literal clause lists and clause IDs/provenance, manifest digest, the full assignment, then builds a procedural binary OR normalization of **every actual clause**. Signed inputs carry negation directly. For each binary OR gate z=a∨b verify the actual three clauses [-z,a,b], [z,-a], [z,-b] on the computed truth value, and assert each original clause-root true under its recorded original clause ID. Root assertions are not treated as new arithmetic theorems; each is the exact same original clause in a conservative gate presentation. Literal-unit clauses need no new gate.

Actual counts: 85,401 new binary OR gates, 86,462 total variables, 298,979 normalized literal clauses (three per new gate plus 42,776 original root assertions). All are checked true on the extended singleton assignment. The certificate stores the actual full extended assignment bits and the SHA256 of the deterministic normalized clause/provenance stream, without needing a duplicate large CNF export. On independent replay every gate/constraint and digest is recomputed. For any scope U (in particular any G695 order K) the tensor S_U is the singleton restriction of this one full assignment; exact existential projections and ordinary point-mass marginals follow immediately. For any additional **finite** syntactic enrichment by unasserted Boolean formula gates, evaluating their deterministic definitions extends the same assignment, hence gives the corresponding exact singleton support. This is a concrete construction on this finite stage, not an all-formulas enumeration or cofinal theorem.

The resource distinction matters: even the unnormalized 1,061-variable stage has 199,065,882 possible scopes of sizes≤3; the binary normalized stage has 107,727,003,932,574 such scopes. The compressed singleton certificate supplies all those local restrictions without listing every table. Finding the singleton by SAT solver is instance-specific and does not give a uniform polynomial-time or P≠NP-based construction on arbitrary complete stages.

## 3. Exact actual 13-clause/13-variable projection: nontrivial rational tensors

Use **only the thirteen literal reason/conflict clauses recorded in R694's RUP certificate** (not all root/gate formulas used in the larger selected parser theorem package). Their stable actual clause IDs, in certificate order, are

    42754,42770,42771,42775,42757,42769,42762,42763,
    42764,42765,42774,42758,42760.

The exact variable union is

    987,999,1010,1020,1051,1054,1055,1056,1057,1058,1059,1060,1061.

Thus this particular projection has **13 clauses, 13 variables**, not a different projection including additional unneeded variables/definitions. Its literal clauses all have width≤3, and each retains the actual original clause provenance (three named theorem roots and relevant literal definitions from the R694 certificate). With no assumption on target atom1020, exhaust all 2^13 assignments to this exact variable union: **24 satisfy** these thirteen clauses, every one with equality atom1020 true. This local count does not assert that all 24 extend to the entire parser stage. It is a clause restriction, not projection of every full-stage model by existential elimination.

Place equal mass 1/24 on each of these genuine local Boolean solutions. Compute all support/probability tables for scopes U of size≤3 by restricting those assignments. The actual numbers are 378 scopes and 1027 immediate subset marginal checks. Every count table is verified to sum to24, to support every contained literal clause, and to project exactly by integer summation onto each immediate subset table (hence every nested pair). These are nonnegative rational local tensors with genuine multiple feasible assignments, not F2 parity weights. Target singleton is concentrated at1020=1. Full counts and exact satisfying local masks are saved and independently recomputed.

## 4. Exact greatest-support closure on this projection

We also test support deduction without selecting the satisfying assignments. For each of the same 378 scopes initialize the support table with **all** assignments satisfying the literal clauses wholly contained in that scope. For every immediate subset W⊂U repeatedly enforce exact existential projection:

    delete a∈S_U if a|W∉S_W;
    delete b∈S_W if no a∈S_U projects to b.

The operation is monotonically decreasing. Every coherent support family satisfying the actual clauses starts as a subset of these initial tables and remains a subset after each deletion, because an unsupported tuple cannot belong to a projection-consistent family. Thus a fixed point with all tables nonempty is the greatest coherent support family; emptying any scope disproves existence of such a family under the current literal constraints. At a fixed point all immediate projection equalities hold, giving every nested equality.

Actual positive case (no extra assumption): converges in **5 passes**, 460 nonempty deletion events, all tables nonempty; the target singleton has only true. Therefore every possible order-three *support* system on these actual reason clauses must force 1020=1, not merely the exhibited uniform rational model. This computation uses literal support pruning; the RUP certificate is used only to locate the actual clause IDs, not to preassign other inferred truth values.

For a separate diagnostic add the literal hypothesis [-1020] (not a genuine source root). The same algorithm empties a scope in **3 passes**, 569 nonempty deletion events. Independent replay reconstructs all initial tables directly from actual clauses, verifies every deleted row is exactly the set lacking a counterpart on the other table at that moment, and checks final positive exact projection consistency / negative empty-scope contradiction. This is a local support exclusion certificate for one artificial negated-conclusion branch; it is not full-stage UNSAT. It mirrors R694's existing local RUP implication with actual three-variable scope geometry rather than a proof-line falsity polynomial.

## 5. Reproducibility and proof scope

Artifacts:
* `experiments/ground_stage/support703.py` modes solve/verify;
* `finder694_parser_stage/g703_model.json` fixed full stage satisfying witness;
* `finder694_parser_stage/g703_support.json` binding, normalized singleton and exact local marginal/deletion certificates.

Both solve and independent verify succeeded; checker now explicitly asserts the report's exact original clause list, variable list, 24 model count, 378 scopes, 1027 marginal checks, normalization counts and pruning-event numbers against immutable input. No alternative projection count is used. Root/definition provenance retained by exact clause-ID binding; this is not proof authentication of the four new native records.

Actual parser stage therefore admits finite G695 support systems, and the particular genuine transition-finder local proof already has productive order-three support geometry on its literal reason cone. This goes beyond saying the earlier R670 model fails: it constructs feasible tensors on actual emitted constraints. It remains a single finite **conditional** stage and a clause restriction. There is no theorem that arbitrary authentic T_A roots, more complete source schemas or cofinally many genuine bad-type stages possess compatible supports, nor that P≠NP supplies their construction. The nonproof of original fixed quadratic L₂ is unchanged.
