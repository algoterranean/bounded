# ATG · Cycle 99 handoff

**Edition 18 · completed through Cycle 98 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v18.zip`. The paper has 185 pages and the ledger has 803 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§151–184, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

## Prior work check

Search across the repository before committing a cycle to a candidate theorem. Start with `doc/RESULT.md`, `doc/PROVED-RESULTS.md`, `doc/plan/tensor_pv1/00_PLAN.md` and `doc/paper/pv1/README.md`. These paths are relative to the project root. The ATG archive contains the ATG records only. The older material is in the parent repository at commit `1e3b25b0`. If only the archive is available, continue the mathematics and mark repository comparison pending.

| Topic | Read in the parent repository | Compare explicitly |
|---|---|---|
| Fixed clocks | `doc/plan/pv1_fixed_clock_speedup.md`, `doc/paper/pv1_fixed_search.tex` | Separate a named solver, an external family of fixed-clock assertions and one sentence quantifying over all programs at exponent two. |
| Proof complexity | `doc/plan/tensor_pv1/84_CONSERVATION.md`, `doc/plan/tensor_pv1/298_LENGTH_FILTER.md`, `doc/paper/pv1/successful-sat-traces.tex`, `doc/paper/pv1/shortest-ef-refutations.tex` | Check the conserved formula class, proof syntax, proof length, uniform construction and who verifies the generator. These are comparison points. Their applicability to PI-99 must be proved. |
| Replay and clocks | `doc/plan/pv1_adaptive_replay_obstruction.md`, `doc/plan/tensor_pv1/01_TARGETS.md`, `doc/plan/tensor_pv1/05_STRATEGIES.md`, `doc/paper/pv1/conditional-independence.tex` | Read Paper 5, especially Theorem 1 and the padding comparison. Identify which party supplies the record, when the run ends, and whether the program is fixed. |

**PI-97 is an independent reproduction in the v1 presentation.** The December 14 note already gives universal replay and the unary-generated model. Paper 5 records the conditional independence argument. The earlier presentation uses degree 1+ℓ(m) and an explicit history to first halt. ATG uses binary k and a supplied successful prefix. In both models a nonstandard degree absorbs a separate polynomial for each generator. The program produces genuine answers. This leaves fixed L₂ open. Do not count another proof with that same mechanism as progress on the fixed clock.

Each report should name its closest earlier argument, give its exact quantifiers and hypotheses, and state what changes mathematically. Compare the source proofs and relevant external literature before claiming novelty. Mark reproductions, substantive extensions, failed transfers and unresolved comparisons separately. Reassign duplicated work to the first unproved step.

## Co-primary work

Keep the whole marked [v1](results/Z/cycle32.md) table, uncapped positive challenge choice, **any** satisfying answer and the final update at (n+2)². T is universal PV₁. The primary proof question is whether P ≠ NP implies T ⊬ L₂. Excluding all externally correct FP refuters would give the stronger NoRef₂. Neither is settled. A perfectly correct quadratic table in a T-model suffices for direct nonproof. [PI-89](proofs/induction65.md) explains the positive comparison through full bounded induction. A variable or nonstandard exponent is outside this test.

### H99-PACK · force a batch on the same table

Read [D94](results/D/cycle94.md), [X96](results/X/cycle96.md), [PI-118](proofs/unknown95.md), [D97](results/D/cycle97.md), [A97](results/A/cycle97.md) and [PI-90](proofs/intervals69.md). A certified selector gives one verified call returning either k errors on distinct short formulas or one long error. The preprocessing is fixed before the call. On stopping, every error of the patch yields a long original error. To make the jump to k outputs through a common polynomial in the table size and unary k, control the single long reply. Fresh calls on a growing dictionary can iterate a polynomial exponent k times. The sparse artificial relation D97c already passes the window test. Use an additional property of SAT, the exact running machine, or the proof of correctness. Distinguish the existential polynomial batch assertion Many from efficient generation.

### H99-LOGIC · sparse errors and certified proofs

Read [Z87b](results/Z/cycle87.md), [L92](results/L/cycle92.md), [A92](results/A/cycle92.md), [Z94](results/Z/cycle94.md), [L96](results/L/cycle96.md), [A97](results/A/cycle97.md), [PI-119](proofs/bands97.md) and [X98](results/X/cycle98.md). Try to obtain the sparse intervals in models of T from P ≠ NP. Semantic local counts and gaps at every fixed diagram size already suffice for T nonproof. For E=T+Dec, a different question, the EF proofs must be present and fit below later represented lengths. Dec says each formula has a valuation satisfying it or an EF refutation with no size bound. A97c uses exclusion of long errors only and a fixed preprocessing flag. Check whether forcing that flag gives a contradiction without a standard EF proof lower bound. Do not silently add Dec to T or infer its conservativity. Independently seek to exclude every T-verified ePK writer, allowing different models for different candidates. No small separator forest for arbitrary proofs has been found.

### H99-MAP · the geometry of a chosen formula

Read [R12a](results/R/cycle12.md), [PI-109](proofs/seeds86.md), [PI-110](proofs/capacity86.md), [R90](results/R/cycle90.md), [PI-116](proofs/walk92.md), [X93](results/X/cycle93.md), [E93](results/E/cycle93.md), [Z96](results/Z/cycle96.md), [R93](results/R/cycle93.md), [E95](results/E/cycle95.md), [G97](results/G/cycle97.md), [G92](results/G/cycle92.md) and [PI-117](proofs/product94.md). Seek an affordable map or split on a formula selected by the actual candidate on a replay table. A high cost by itself does not imply difficult search. The input/output coefficient μ is allowed arbitrary shared computation, with no deduction of native runtime from μ. The support norm B multiplies. The one-sided cost 1+C need not. One useful target is a verified transformation from a proof-selected batch to a map with small μ on a domain of small B. Another is an algorithm finding splits with low maximal-mask counts. Finding a topological circuit and computing an order of its seeds are separate obligations. Test any proposed order-free bound against the full probe domain and the two counterexamples in [X96](results/X/cycle96.md). Use Strassen for the baseline. Keep the faster preprint corollary separate.

### Assignments

| Role | First falsifiable task |
|---|---|
| G | Test quantitative product bounds with non-Cartesian input restrictions, imperfect correctness and repeated answers. |
| A | Attack batch growth after sharing proofs or patches. Check the cost of changing the table at every step. |
| L | Try to obtain sparse intervals in a T-model. Separate universal proofs from semantic gaps. |
| E | Exploit actual circuit support or improve projection joins. Pay for the construction and sorting. |
| X | Break PI-118 and PI-119 or the first proposed connection to proof-selected batches. Check the exact clock. |
| R | Produce a low-cost map or split from the selected formula. Permit any completion. |
| D | Test Many and common polynomial generation independently under P ≠ NP. Compare D97c. |
| Z | Compare A97c with bare T and reassess the weakest completion premise. |

With four slots start G, A and L alongside the PI, then refill with E, X, R, D and Z. Share promising discoveries with independent reviewers. Reassign approaches that reproduce earlier work. Maintain co-primary effort on geometry and direct nonproof. An R12a lemma is limited to the specified replay programs. Earlier variable-clock and circuit questions remain secondary.

Append new identifiers, keep historical artifacts, update the paper, ledger, graph, failed approaches, literature, status, report and log. Verify the new archive after clean extraction including the full transcript and PDF rebuild. A successful test or a local Lean lemma does not establish the paper's main claims.

### Restart prompt

> Resume ATG at Cycle 99 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_99_HANDOFF.md`, verify edition 18 before editing, and activate all eight roles at maximum concurrency in waves.
>
> Keep arithmetic tensor geometry and direct PV₁ nonproof co-primary. Start from PI-118 and PI-119. Try to force many distinct failures within one polynomial horizon or construct sparse error intervals in PV₁ models. Use the actual selected formulas to test PI-117, G97b and Z96c, charging the cost of finding a representation. Independently attack the verified printer in Z87b. Keep the fixed inclusive quadratic v1 clock and P ≠ NP ⇒ NoRef₂ as the stronger objective.
>
> Run multiple cycles autonomously. Check repository and literature precedents, treat PI-97 as a reproduction, review central claims independently, preserve earlier results, update all records and verify a fresh continuation package.
