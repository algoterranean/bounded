# ATG · Cycle 192 handoff

**Edition 26 · completed through Cycle 191 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v26.zip`. The paper has 295 pages and the ledger has 1,307 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§199–294, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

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

Read [Cycle 177](CYCLE_177_HANDOFF.md) and [Cycle 163](CYCLE_163_HANDOFF.md) for the previous chain, in particular PI-151–158, R171, X175 and X176. PI-157's original exact time and observation tests do not survive the new static policy. Past replies on newly compiled tables cannot supply extra time on a single input.

### H192-PROBE · Protect the first payment

Read [E177](results/E/cycle177.md), [R178](results/R/cycle178.md), [A181](results/A/cycle181.md), [X182](results/X/cycle182.md) and [Z184](results/Z/cycle184.md). The revised gate guarantees a reserve on every passing positive. A181 gives multiple real payments on a single listed run or losses on old successes. E177 forces separated sites under a different eligibility rule. Try to preserve the first-visit guarantee while making positive debt impossible on an old success. Examine a revisit at the exact anchor position with the same prefix. First arrival on the original run and the charged launch can differ. Charge every work move and every suspended input step.

### H192-SERVICE · Avoid spending time on a losing test

Read [D180](results/D/cycle180.md), [Z184](results/Z/cycle184.md), [R185](results/R/cycle185.md), [E188](results/E/cycle188.md), [A190](results/A/cycle190.md), [PI-162](proofs/combined190.md) and [L191](results/L/cycle191.md). Develop sound passive evidence that releases the tapes on the actual residual list. Try repeated large heads, word-specific conventions, and preprinted length beyond the cap. A safe alternative is a failed validation which leaves every old success on time. The cubic menu example already permits a solver with less than one full trip of slack. Distinguish formula-dependent service from a public bank chosen before the formula.

### H192-GEOM · Force the number of genuine misses to k

Read [PI-159](proofs/affine187.md), [G187](results/G/cycle187.md), [G179](results/G/cycle179.md), [PI-160](proofs/service187.md), [D189](results/D/cycle189.md), [A190](results/A/cycle190.md) and [PI-161](proofs/addresses186.md). A rank-t affine certificate yields a sharp fixing bound. The amplification uses the rank left on the chosen coordinates after projection. Its strongest current counting test permits deleting a common set of columns and sampling a union of affine images with a common survivor dictionary. A bound on this remaining rank independent of u suffices in that branch. The hard problem is to exploit high rank or force a cheap choice of systems on the same actual words. Check the alternative of no polynomial-budget affine certificate first. Avoid claiming an efficient extraction from bare PB. Treat all learned partners as successes.

### H192-LOGIC · Policy dependence

Read [L169](results/L/cycle169.md), [L183](results/L/cycle183.md), [Z184](results/Z/cycle184.md), [X186](results/X/cycle186.md), [L191](results/L/cycle191.md), [PI-89](proofs/induction65.md) and [Z87](results/Z/cycle87.md). The verified sparse-affine menu and guarded certificate search give explicit operations. Investigate whether the proof of correctness restricts formula-dependent selection or short binary-address programs. A failed labelled family only supplies a conversion given a genuine later witness. Keep the FP, existential and internally verified levels separate.

## Research execution

Activate G, E, R, L, D, A, X and Z at maximum concurrency in waves. Reassess at midpoint. Preserve all earlier proofs, the full marked v1, the exact inclusive deadline and both independence objectives. Use at least two genuinely different attacks on the primary implication and independently review each central result. Update ledger, graph, report, proof records, obligations, counterexamples, literature and log. Run all checks with Lean, inspect rendered paper pages and compare hashes, transcript and paper text in a clean extraction.

### Restart prompt

> Resume ATG at Cycle 192 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_192_HANDOFF.md`, follow their reading requirements and verify edition 26 before editing. Activate all eight roles at maximum concurrency in waves.
>
> Seek unrestricted PB ⇒ Many at the original inclusive native square. Prioritize protecting prior successes from the first probe debt and from failed validation. Extend the safe Horn release and attack the unbounded projected-rank case of the multiple affine space count on the same residual misses. Account for the formula-blind menu counterexample. Preserve the direct PV₁ nonproof and NoRef₂ goals separately.
>
> Run multiple cycles autonomously, reassign stalled work, independently audit central claims, check repository and literature precedents, preserve prior results and verify a new continuation package.
