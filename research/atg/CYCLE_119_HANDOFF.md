# ATG · Cycle 119 handoff

**Edition 20 · completed through Cycle 118 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v20.zip`. The paper has 216 pages and the ledger has 958 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§185–215, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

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

At the exact inclusive v1 clock does PB imply Many? PB supplies one positive miss through a fixed polynomial in the full marked length. Many supplies k distinct missed formula words through a single polynomial in marked length plus unary k. Give about three quarters of effort to time and its alternatives. Read [v1](results/Z/cycle32.md), [D94](results/D/cycle94.md), [PI-118](proofs/unknown95.md), [A99](results/A/cycle99.md), [D101](results/D/cycle101.md), [PI-89](proofs/induction65.md) first. No general linear speedup. No change of alphabet, work walls, tape count, output, degree or program-size convention. Accept any satisfying answer.

### H119-MATCH

Start with [PI-132](proofs/original117.md), [PI-133](proofs/edges118.md) and [X118](results/X/cycle118.md). Follow [L114](results/L/cycle114.md), [PI-131](proofs/columns116.md), [Z115](results/Z/cycle115.md), [Z117](results/Z/cycle117.md) and [L117](results/L/cycle117.md). These results concern the original e. Analyze first the strongest possible agreement. Even identical raw partners leave the disputed updates. Look for a way to shorten execution after an early commitment on F while preserving all other successes. In a separate attack, use diversity to force an actual error or inexpensive recovery. Merely adding another statistic needs a demonstrated consequence. Test the cost of comparing suffixes beyond the first sentinel and of restoring changes after a mismatch.

### H119-TIME

Read [PI-125](proofs/unit110.md), [PI-126](proofs/path111.md), [A110](results/A/cycle110.md), [D111](results/D/cycle111.md), [E112](results/E/cycle112.md) and [X115](results/X/cycle115.md). The probe charge is real, and controller delay can mimic high transport. Seek safe progress at the hidden wall or a geometry that detects useless motion. For an alternative to tagging, read [PI-127](proofs/merge112.md), [X113](results/X/cycle113.md), [Z113](results/Z/cycle113.md) and [X114](results/X/cycle114.md). Charge the states and then the complete destination widths. Improving a logarithm alone cannot cover an arbitrary PB degree.

### H119-PROOF

Read [Z110](results/Z/cycle110.md), [PI-128](proofs/price113.md), [PI-129](proofs/density114.md), [L108](results/L/cycle108.md), [Z87](results/Z/cycle87.md) and [PI-123](proofs/intervals105.md). Keep an existential polynomial bound, FP selection and verification in universal PV₁ separate. Pursue a direct contradiction from a verified selector and P ≠ NP. Generic collection of total relations leaves a partial-rank obstruction. PI-97 is a reproduction. Do not presume Dec or infer independence from a batch theorem.

## Work allocation and checks

G and R should attack raw agreement and witness recovery. E and A should test compiler costs. D should try direct untagged transfer. L and Z should probe verified selection, and X should seek a counterexample to every central inference. Rotate reviewers, give successful agents the next challenge, and retire duplicated approaches. Preserve baseline and historical proofs. Rebuild the paper and inspect all new pages. Verify the ledger and links, then compare the full transcript, manifest and rebuilt PDF text on clean extraction.

### Restart prompt

> Resume ATG at Cycle 119 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_119_HANDOFF.md`, verify edition 20 before editing, and activate all eight roles at maximum available concurrency in waves.
>
> Keep removing D101’s logarithmic increment primary. Start with the original-program alternative PI-132, PI-133 and X118d. Attack the case G=F for every tag and the distinct-partner cases separately. Seek a success-preserving native acceleration despite X115c or a direct improvement on Z113b for ordinary PB. Preserve every v1 convention and the final inclusive update.
>
> Run multiple cycles autonomously. Independently audit central claims, compare earlier work and literature, preserve all records and verify a fresh continuation package. Keep P ≠ NP ⇒ PV₁ ⊬ L₂ and the stronger NoRef₂ objective separate.
