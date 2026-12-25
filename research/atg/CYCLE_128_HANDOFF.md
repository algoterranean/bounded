# ATG · Cycle 128 handoff

**Edition 21 · completed through Cycle 127 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v21.zip`. The paper has 230 pages and the ledger has 1,034 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§199–229, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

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

Does PB imply Many at the original inclusive Q(n)=(n+2)²? Keep about three quarters of effort here. PB gives one witnessed miss by a polynomial in the complete marked program. Many requires k distinct missed formula words through one polynomial in marked length plus unary k. D101 works for every positive fixed rational increment, and zero remains open. Read [v1](results/Z/cycle32.md), [D94](results/D/cycle94.md), [D101](results/D/cycle101.md), [PI-118](proofs/unknown95.md), [PI-132](proofs/original117.md) and [PI-133](proofs/edges118.md). Keep the two ternary work tapes, hidden origins, arbitrary positive challenges, all satisfying answers, exact widths and final permitted emission. Do not assume general linear speedup.

### H128-TIME · Exploit the cost of preparing dense data

Start with [PI-140](proofs/grammar127.md), [X127](results/X/cycle127.md), [G127](results/G/cycle127.md) and [A127](results/A/cycle127.md). Reconstruct the exact scheduling from [PI-125](proofs/unit110.md), [PI-135](proofs/marker121.md), [PI-136](proofs/packed122.md), [PI-137](proofs/maps123.md) and [PI-139](proofs/context126.md). Read [X124](results/X/cycle124.md), [A124](results/A/cycle124.md), [X125](results/X/cycle125.md) and [X126](results/X/cycle126.md) before claiming a stronger decoder.

G127b allows every effect on a long region but invests work in encoding it and does not solve all other positive inputs. Seek a compiler which uses preparation, context on both tapes, or success on continuations to pay for this region. Account for an early return, an unpredictable mismatch, dense rewrites and further use of both work tapes. Alternatively prove that enough eligible trips occur on one actual tagged success. For h-bit tags explicitly compare to 2h(n+2)+h². Improving the rate on a class with no guaranteed trips alone is secondary.

### H128-REPAIR · Avoid full reconstruction

Read [PI-127](proofs/merge112.md), [Z113b](results/Z/cycle113.md), [X119](results/X/cycle119.md), [E119](results/E/cycle119.md), [PI-134](proofs/passive120.md), [R120](results/R/cycle120.md), [G122](results/G/cycle122.md) and [X121](results/X/cycle121.md). Target only errors escaping cheap candidate validation. Charge the full state and destination cost. Large polynomial PB degrees must be allowed. Separate a short list on which early validation succeeds from a late scan that no compatible output can repair. For a geometric route read [R123](results/R/cycle123.md), [G124](results/G/cycle124.md), [PI-138](proofs/transfer125.md) and [G125](results/G/cycle125.md). Require actual time savings, disjoint unavoidable work or recovery on a selected challenge.

### H128-PROOF · What a verified selector adds

Read [PI-89](proofs/induction65.md), [Z87](results/Z/cycle87.md), [L108](results/L/cycle108.md), [L121](results/L/cycle121.md), [Z121](results/Z/cycle121.md) and [A125](results/A/cycle125.md). Seek actual families whose seed fibers admit the individual power covers. No such covers are known from verified selection. Treat Dec, total collection, and partial ranks separately. The immediate objective is direct PV₁ nonproof of L₂ under P ≠ NP. The stronger goal is NoRef₂ under that assumption. An exact batch theorem alone implies neither.

## Allocation and completion

Use all eight roles at maximum concurrency in waves. E and A should work on physical compilers, G on geometry, D on untagged alternatives, R on recovery, L and Z on verification and X on adversarial tests. Rotate reviewers and continue after the first wave. Preserve previous proofs, baseline files and historical handoffs. Check ledger IDs, all local links, finite tests and Lean, inspect rendered paper pages, and compare hashes, transcript and rebuilt PDF text in a clean extraction.

### Restart prompt

> Resume ATG at Cycle 128 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_128_HANDOFF.md`, follow their reading requirements, verify edition 21 before editing and activate all eight roles at maximum concurrency in waves.
>
> Keep PB ⇒ Many at the exact native v1 deadline primary. Start with PI-140, X127, A127 and G127b. Seek computational savings covering the preparation and use of dense ternary regions, or a route bypassing reconstruction, including repair under ordinary polynomial PB. Keep direct PV₁ nonproof under P ≠ NP and the stronger NoRef₂ objective separate.
>
> Run multiple cycles autonomously, require independent adversarial review, check prior work, preserve all records and verify a fresh continuation package.
