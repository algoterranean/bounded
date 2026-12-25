# ATG · Cycle 138 handoff

**Edition 22 · completed through Cycle 137 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v22.zip`. The paper has 244 pages and the ledger has 1,096 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§199–243, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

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

### H138-TIME · Earn the first trial and pay for later failures

Start with [PI-143](proofs/trial134.md), [X135](results/X/cycle135.md), [PI-142](proofs/terminal132.md) and [X133c](results/X/cycle133.md). Seek a guarantee on **actual** tagged successes. Pay the cost of unsuccessful triggers. Test whether short trials can share a single relocation even when both work tapes change and the input reverses. Attack the need for spare space or long stretches of predictable geometry. Compare [PI-141](proofs/restore130.md), [A129](results/A/cycle129.md), [X131](results/X/cycle131.md), [E128](results/E/cycle128.md) and [E132](results/E/cycle132.md). For N=n+h cover 2h(n+2)+h².

Use [G128](results/G/cycle128.md), [A134](results/A/cycle134.md), [G132](results/G/cycle132.md), [PI-144](proofs/learn135.md) and [G136](results/G/cycle136.md) to identify costly preparation at distinct locations. Look for a way to save actual time during preparation. The rank-18 array may be decoded with information outside its slots. Merely raising a rate with no guarantee of use is secondary.

### H138-REPAIR · Attack the actual unrepaired word

Read [PI-127](proofs/merge112.md), [Z113](results/Z/cycle113.md), [R120](results/R/cycle120.md), [PI-134](proofs/passive120.md), [R129](results/R/cycle129.md), [PI-145](proofs/passes137.md) and [R137](results/R/cycle137.md). Force a batch when no early compatible return exists, including the case of wide clauses followed by a very late first scan. Try to combine a paid reread with a true alternative assignment on a different error. Use [D129](results/D/cycle129.md) for an independent normalization strategy. Test every proof against [X128](results/X/cycle128.md), [L130](results/L/cycle130.md), [D133](results/D/cycle133.md) and [R134](results/R/cycle134.md). The common-word premise does not follow from PB by exchanging quantifiers.

### H138-PROOF · Keep verified selection separate

Read [PI-89](proofs/induction65.md), [Z87](results/Z/cycle87.md), [L108](results/L/cycle108.md), [L121](results/L/cycle121.md), [Z121](results/Z/cycle121.md), [A125](results/A/cycle125.md) and [Z130](results/Z/cycle130.md). Construct actual avoiding families or prove a barrier for the represented seed action. Separate PB, FP and PV₁-verified generation. Neither immediate P ≠ NP ⇒ PV₁ ⊬ L₂ nor stronger P ≠ NP ⇒ NoRef₂ follows from a batch theorem alone.

## Allocation and completion

Use all eight roles at maximum concurrency in waves. E and A handle restoration, G the geometry of preparation, D and R native alternatives, L and Z verification, X adversarial review. Rotate reviews and reassign stalled work. Preserve the baseline, earlier proofs and guides. Check the ledger DAG, local links, Python, Lean, rendered paper and a clean archive extraction including manifest, transcript and rebuilt PDF text.

### Restart prompt

> Resume ATG at Cycle 138 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_138_HANDOFF.md`, follow the reading list, verify edition 22 before editing and activate all eight roles in parallel waves.
>
> Prioritize unrestricted PB ⇒ Many at the inclusive native v1 clock. Force actual savings after unsuccessful PI-143 trials, exploit preparation without double charging reuse, and independently repair the errors escaping PI-145 and R137. Keep the direct PV₁ nonproof and stronger NoRef₂ objectives separate.
>
> Run multiple cycles autonomously. Require independent review and prior-work checks, preserve all results, update the records and verify a fresh continuation package.
