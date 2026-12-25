# ATG · Cycle 163 handoff

**Edition 24 · completed through Cycle 162 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v24.zip`. The paper has 270 pages and the ledger has 1,211 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§199–269, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

## Prior work check

Search across the repository before committing a cycle to a candidate theorem. Start with `doc/RESULT.md`, `doc/PROVED-RESULTS.md`, `doc/plan/tensor_pv1/00_PLAN.md` and `doc/paper/pv1/README.md`. These paths are relative to the project root. The ATG archive contains the ATG records only. The older material is in the parent repository at commit `1e3b25b0`. If only the archive is available, continue the mathematics and mark repository comparison pending.

| Topic | Read in the parent repository | Compare explicitly |
|---|---|---|
| Fixed clocks | `doc/plan/pv1_fixed_clock_speedup.md`, `doc/paper/pv1_fixed_search.tex` | Separate a named solver, an external family of fixed-clock assertions and one sentence quantifying over all programs at exponent two. |
| Proof complexity | `doc/plan/tensor_pv1/84_CONSERVATION.md`, `doc/plan/tensor_pv1/298_LENGTH_FILTER.md`, `doc/paper/pv1/successful-sat-traces.tex`, `doc/paper/pv1/shortest-ef-refutations.tex` | Check the conserved formula class, proof syntax, proof length, uniform construction and who verifies the generator. These are comparison points. Their applicability to PI-99 must be proved. |
| Replay and clocks | `doc/plan/pv1_adaptive_replay_obstruction.md`, `doc/plan/tensor_pv1/01_TARGETS.md`, `doc/plan/tensor_pv1/05_STRATEGIES.md`, `doc/paper/pv1/conditional-independence.tex` | Read Paper 5, especially Theorem 1 and the padding comparison. Identify which party supplies the record, when the run ends, and whether the program is fixed. |

**PI-97 is an independent reproduction in the v1 presentation.** The December 14 note already gives universal replay and the unary-generated model. Paper 5 records the conditional independence argument. The earlier presentation uses degree 1+ℓ(m) and an explicit history to first halt. ATG uses binary k and a supplied successful prefix. In both models a nonstandard degree absorbs a separate polynomial for each generator. The program produces genuine answers. This leaves fixed L₂ open. Do not count another proof with that same mechanism as progress on the fixed clock.

Each report should name its closest earlier argument, give its exact quantifiers and hypotheses, and state what changes mathematically. Compare the source proofs and relevant external literature before claiming novelty. Mark reproductions, substantive extensions, failed transfers and unresolved comparisons separately. Reassign duplicated work to the first unproved step.

## Primary question

PB gives one witnessed miss by a polynomial in full marked length m. Many requires k distinct missed formula words through one polynomial in m plus unary k. Seek unrestricted PB ⇒ Many at the inclusive Q(n)=(n+2)². Use about 85% effort for the exact-clock problem. Read [v1](results/Z/cycle32.md), [D94](results/D/cycle94.md), [PI-118](proofs/unknown95.md), [A99](results/A/cycle99.md), [D101](results/D/cycle101.md), [PI-132](proofs/original117.md) and [PI-133](proofs/edges118.md). D101's positive increment has yet to be removed. Keep all 36 rows, both ternary tapes with hidden origins, exact widths, arbitrary positive words and any satisfying answer. Charge the final output and every physical operation. No general speedup is available here without proof.

### H163-LIST · Remove the two escapes before counting

Follow [PI-134](proofs/passive120.md), [R120](results/R/cycle120.md), [R129](results/R/cycle129.md), [R139](results/R/cycle139.md), [PI-145](proofs/passes137.md), [PI-149](proofs/automata148.md), [Z148](results/Z/cycle148.md), [R150](results/R/cycle150.md), [D153](results/D/cycle153.md). Read [PI-151](proofs/escrow156.md), [R158](results/R/cycle158.md), [PI-152](proofs/resistant160.md), [X160](results/X/cycle160.md), [PI-153](proofs/intercept161.md), [D161](results/D/cycle161.md) and [X162](results/X/cycle162.md).

First target a missed word of maximum name above the polynomial observer cap, or with an absent or unaffordable first scan. Try a deferred width representation and output rule that covers a sparse actual list while staying sound on prior successes. Charge full unary traversals and arbitrary early exits. Can information in the long name run pay for these interventions? A larger polynomial cap can enlarge the PB reply. It is invalid to choose a cap from that same reply.

In parallel, strengthen the common-prefix count beyond a constant times a logarithm. The identity words are genuine errors. Their J partners are distinct **successes** and may have other satisfying answers. Look for compression or a simultaneous correction exploiting these incompatibilities. [G122](results/G/cycle122.md) and [X159](results/X/cycle159.md) test passive and history-only shortcuts. Explore whether the early cut of [L154](results/L/cycle154.md) allows an efficient restart on this prefix. A restricted initialization or extra input scan must be charged.

### H163-TIME · Recover costs on a general input

Start with [PI-146](proofs/funded139.md), [PI-147](proofs/local144.md), [PI-148](proofs/seams147.md), [A147](results/A/cycle147.md) and [PI-150](proofs/portfolio151.md). Pay the exact 2h(n+2)+h² difference from slack and net gain. The finite portfolio method handles the order of choices and permits a single computation that defeats all choices.

Read [E149](results/E/cycle149.md), [X149](results/X/cycle149.md), [G151](results/G/cycle151.md), [A152](results/A/cycle152.md), [X154](results/X/cycle154.md), [E158](results/E/cycle158.md), [A159](results/A/cycle159.md), [G160](results/G/cycle160.md), [E162](results/E/cycle162.md) with [PI-144](proofs/learn135.md). Attack unpredictable departures from the learned alignment and the first unencodable eviction. Repay migration and recover all later access. Avoid examples defeated by exchanging tape roles. Seek coverage of actual selected successes, or a proof forcing the repair alternative. No general linear speedup.

### H163-PROOF · Use actual policy information

Read [PI-89](proofs/induction65.md), [Z87](results/Z/cycle87.md), [L99](results/L/cycle99.md), [Z130](results/Z/cycle130.md), [L141](results/L/cycle141.md), [L154](results/L/cycle154.md), [Z155](results/Z/cycle155.md), [L157](results/L/cycle157.md) and [X159](results/X/cycle159.md). Can a verification proof limit dependence on the current table? Hitting tests chosen before the reply are different from predictions made after learning their contents. Preserve the distinction between PB, FP generation, and T-verified generation. Neither P ≠ NP ⇒ PV₁ ⊬ L₂ nor P ≠ NP ⇒ NoRef₂ follows from Many alone.

## Allocation and completion

Activate G, E, R, L, D, A, X and Z at maximum concurrency in waves. Suggested split after the midpoint review is 45% repair and actual lists, 25% acceleration, 20% geometry, 10% logic. Reassess with explicit evidence. Require independent review on central implications, including any claimed removal of the initial escapes. Preserve previous work. Test the ledger graph, local links, Python, Lean and rendered pages. Compare all manifest entries, verification transcript and rebuilt PDF text after clean extraction.

### Restart prompt

> Resume ATG at Cycle 163 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_163_HANDOFF.md`, follow the reading requirements, verify edition 24 before editing and activate all eight roles at maximum concurrency in waves.
>
> Seek unrestricted PB ⇒ Many at the inclusive native square. Prioritize removing the width and first-scan escapes in PI-153 and amplifying D161b's actual common-prefix misses to k. Keep unexpected evictions and full-speed input in parallel. Treat X162c's partners as successes and keep both independence objectives distinct.
>
> Run multiple cycles autonomously, review all central claims independently, check precedents, preserve all earlier work and verify a fresh continuation package.
