# ATG · Cycle 177 handoff

**Edition 25 · completed through Cycle 176 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v25.zip`. The paper has 281 pages and the ledger has 1,263 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§199–280, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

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

Read the [previous handoff](CYCLE_163_HANDOFF.md) for the earlier proof dependencies including PI-151–153, D161b and X162. The current results replace some initial conditions with measured alternatives. Use the enlarged aligned radius of PI-158 when applying the two tests to the same list. The cutoff covers L. Keep each actual candidate period fixed across all trial primes. A partner described as a success throughout this edition remains a success.

### H177-SERVICE · Remove the cost of testing before release

Read [A167](results/A/cycle167.md), [PI-154](proofs/measure168.md), [R171](results/R/cycle171.md), [PI-155](proofs/fork170.md), [PI-156](proofs/residue171.md), [X172](results/X/cycle172.md), [G173](results/G/cycle173.md), [PI-158](proofs/passes176.md) and [X176](results/X/cycle176.md). Compare [R129](results/R/cycle129.md).

Start with the actual successes on which a validation trip or a measurement loses time. Can an adaptive intervention read enough to choose the right length, yet release a suspended calculation without losing a final-update acceptance? Try using the learned rows to choose fewer trips on actual losses. The fixed-guess and measured losses can coincide on a supplied family with identical answers. Find a use for the guarded list or the ability to change the policies.

Attack the remaining support condition separately. A formula can have many distinct indices but a simple periodic answer, or force a conflict for every available period. Study short descriptions valid for all selected clauses and the cost of certifying them during the charged passes. A large square-root bound in the reply length cannot be installed as finite control before PB.

### H177-PROBE · Recover the actual debt

Read [R163](results/R/cycle163.md), [X168](results/X/cycle168.md), [E166](results/E/cycle166.md), [Z170](results/Z/cycle170.md), [E174](results/E/cycle174.md), [PI-157](proofs/debt175.md) and [X175](results/X/cycle175.md). Use D and H polynomial, H≥4D, retaining the right suffix trie across renewals. Can any retreat through a long, known H-bit block repay its debt even when both work heads move and write at full speed? Try avoiding the probe entirely when the same context occurs earlier. Check the old success with exactly the same alarm position and time as a missed word. A reserve on that miss need not be available for a longer continuation. Trials with separate tables cannot pool their savings.

### H177-GEOM · Use information on actual words

Read [D164](results/D/cycle164.md), [G165](results/G/cycle165.md), [PI-156](proofs/residue171.md), [PI-158](proofs/passes176.md) and [G173](results/G/cycle173.md). The two alternatives use the same B, yet their anchors can differ. Test whether a single class must exhibit both. An identity on private names has no general implication for answer rank. Keep the logarithmic count separate from k and the crossing lower bound separate from unrestricted computation.

### H177-LOGIC · What does the current reply reveal?

Read [L169](results/L/cycle169.md), [Z170](results/Z/cycle170.md), [L154](results/L/cycle154.md), [X159](results/X/cycle159.md), [PI-89](proofs/induction65.md) and [Z87](results/Z/cycle87.md). A short list extracted from one foreign name contains the current prime index. Can proof verification limit how a response reveals that index? Separate a history-only predictor from a procedure observing the current policy. PB gives existence. Conditional FP conversions take an FP first selector. A T-verified response must verify the actual guards.

## Research execution

Activate G, E, R, L, D, A, X and Z at maximum concurrency in waves. Suggested allocation is 40% probe and amortization, 30% service and dense supports, 20% geometry and amplification, 10% logic. Reassess at midpoint. Preserve the full marked v1 conventions and all earlier proofs. Require independent review. After updates test ledger, links, all Python and Lean files in the suite and rendered pages. After clean extraction compare manifest, verification transcript and rebuilt paper text. Any new implication for independence needs its own proof.

### Restart prompt

> Resume ATG at Cycle 177 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_177_HANDOFF.md`, follow their reading requirements and verify edition 25 before editing. Activate all eight roles at maximum concurrency in waves.
>
> Seek unrestricted PB ⇒ Many at the inclusive native square. Start with PI-157's actual retreats and PI-158's losses on old successes. Recover probe debt or avoid it entirely. Remove the distinct-name restriction and exploit PI-156’s geometry on actual challenges. Treat G173's private-name counterexample explicitly. Keep both independence objectives distinct.
>
> Run multiple research cycles autonomously, independently audit central claims, check repository and literature precedents, preserve all prior work and verify a fresh continuation package.
