# ATG · Cycle 149 handoff

**Edition 23 · completed through Cycle 148 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v23.zip`. The paper has 258 pages and the ledger has 1,156 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§199–257, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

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

### H149-TIME · Force the first savings and handle the input

Read [PI-125](proofs/unit110.md), [PI-126](proofs/path111.md), [X115c](results/X/cycle115.md), [E119](results/E/cycle119.md), [E128](results/E/cycle128.md), [PI-143](proofs/trial134.md), [E138](results/E/cycle138.md), [X138](results/X/cycle138.md) and [X142](results/X/cycle142.md). Then work through [PI-146](proofs/funded139.md), [PI-147](proofs/local144.md), [X145](results/X/cycle145.md), [PI-148](proofs/seams147.md), [A147](results/A/cycle147.md) and [X147](results/X/cycle147.md).

The main issue is earning sufficient **actual** time. A safe trial can decline forever. PI-146 returns a tape to raw operation at retirement. It cannot donate a nonexistent balance or silently supply an unshifted tape earlier. Attack full-speed input travel, including trips with both work heads moving. Combine certified input folding with simultaneous work service. Cover Q(n+h)−Q(n)=2h(n+2)+h² on actual tagged successes. Try to select an effective boundary before seeing a PB reply. Keep A147c's quantifier order explicit. Recover on arbitrary live exits and include failed attempts.

### H149-GEOM · Detect recoverable preparation

Compare [G128](results/G/cycle128.md), [A134](results/A/cycle134.md), [PI-144](proofs/learn135.md), [G136](results/G/cycle136.md), [G138](results/G/cycle138.md), [A139](results/A/cycle139.md), [E143](results/E/cycle143.md) and [G146d](results/G/cycle146.md). Attack the reliance on an advancing fresh tape and later release. Use source information beyond isolated slots, account for every eviction and require savings after subsequent reuse.

### H149-REPAIR · Cover an actual guarded list

Read [PI-127](proofs/merge112.md), [Z113](results/Z/cycle113.md), [R120](results/R/cycle120.md), [PI-134](proofs/passive120.md), [G122](results/G/cycle122.md), [PI-145](proofs/passes137.md), [R139](results/R/cycle139.md), [Z141](results/Z/cycle141.md), [D143](results/D/cycle143.md), [G146](results/G/cycle146.md), [PI-149](proofs/automata148.md) and [Z148](results/Z/cycle148.md). Test joint certificates on the residual list after guaranteed failures are handled. Compare the obstruction with the actual timing of an irreversible wrong bit. Seek a way around the width and time bounds. For equal-length alternatives read [D140](results/D/cycle140.md) and [R145](results/R/cycle145.md), comparing [L130](results/L/cycle130.md), [D133](results/D/cycle133.md) and [R134](results/R/cycle134.md). Pay for all ambiguous scans.

### H149-PROOF · Verified replies

Read [PI-89](proofs/induction65.md), [Z87](results/Z/cycle87.md), [L108](results/L/cycle108.md), [Z130](results/Z/cycle130.md), [L141](results/L/cycle141.md) and [D143b](results/D/cycle143.md). A particular verified selector can concentrate under long-input equivalence. Attack genuine changes of success. Distinguish PB, FP generation and T-verified generation. Neither P ≠ NP ⇒ PV₁ ⊬ L₂ nor P ≠ NP ⇒ NoRef₂ follows from Many alone.

## Allocation and completion

Use G, E, R, L, D, A, X and Z at maximum concurrency in waves. Initially use 45% effort for reversible execution, 20% for geometry, 25% for repair and 10% for logic. Rotate independent reviewers. Preserve all earlier records, test the ledger graph, links, Python and Lean, inspect rendered pages and compare the manifest, transcript and rebuilt PDF text from a clean archive.

### Restart prompt

> Resume ATG at Cycle 149 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_149_HANDOFF.md`, follow the reading requirements, verify edition 23 before editing and activate all eight roles at maximum concurrency in waves.
>
> Keep unrestricted PB ⇒ Many at the inclusive native quadratic clock primary. Force the first savings, address full-speed input motion and make PI-148 pay on actual selected runs. In parallel attack the guarded list escaping PI-149 and Z148. Keep the two independence objectives distinct.
>
> Run multiple research cycles autonomously, check prior work, require independent adversarial review, preserve the historical record and verify a fresh continuation package.
