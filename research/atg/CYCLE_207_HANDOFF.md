# ATG · Cycle 207 handoff

**Edition 27 · revised handoff · completed through Cycle 206 · 23 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-23_v27_handoff.zip`. The original v27 archive preserves the earlier priorities. The paper has 307 pages and the ledger has 1,349 entries. Run from `atg/`.

```sh
set -e
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [strategic review](STRATEGIC_REVIEW.md), [decision history](STRATEGIC_ASSESSMENT.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§199–306 and the source proofs linked below, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

## Prior work check

Search across the repository before committing a cycle to a candidate theorem. Start with `doc/RESULT.md`, `doc/PROVED-RESULTS.md`, `doc/plan/tensor_pv1/00_PLAN.md` and `doc/paper/pv1/README.md`. These paths are relative to the project root. The ATG archive contains the ATG records only. The older material is in the parent repository at commit `1e3b25b0`. If only the archive is available, continue the mathematics and mark repository comparison pending.

| Topic | Read in the parent repository | Compare explicitly |
|---|---|---|
| Fixed clocks | `doc/plan/pv1_fixed_clock_speedup.md`, `doc/paper/pv1_fixed_search.tex` | Separate a named solver, an external family of fixed-clock assertions and one sentence quantifying over all programs at exponent two. |
| Proof complexity | `doc/plan/tensor_pv1/84_CONSERVATION.md`, `doc/plan/tensor_pv1/298_LENGTH_FILTER.md`, `doc/paper/pv1/successful-sat-traces.tex`, `doc/paper/pv1/shortest-ef-refutations.tex` | Check the conserved formula class, proof syntax, proof length, uniform construction and who verifies the generator. These are comparison points. Their applicability to PI-99 must be proved. |
| Replay and clocks | `doc/plan/pv1_adaptive_replay_obstruction.md`, `doc/plan/tensor_pv1/01_TARGETS.md`, `doc/plan/tensor_pv1/05_STRATEGIES.md`, `doc/paper/pv1/conditional-independence.tex` | Read Paper 5, especially Theorem 1 and the padding comparison. Identify which party supplies the record, when the run ends, and whether the program is fixed. |

**PI-97 is an independent reproduction in the v1 presentation.** The December 14 note already gives universal replay and the unary-generated model. Paper 5 records the conditional independence argument. The earlier presentation uses degree 1+ℓ(m) and an explicit history to first halt. ATG uses binary k and a supplied successful prefix. In both models a nonstandard degree absorbs a separate polynomial for each generator. The program produces genuine answers. This leaves fixed L₂ open. Do not count another proof with that same mechanism as progress on the fixed clock.

Each report should name its closest earlier argument, give its exact quantifiers and hypotheses, and state what changes mathematically. Compare the source proofs and relevant external literature before claiming novelty. Mark reproductions, substantive extensions, failed transfers and unresolved comparisons separately. Reassign duplicated work to the first unproved step.

## Cycle 207 · Start with the consequence

Under P ≠ NP, exclude a single externally correct uniform FP refuter R on every valid program (**NoRef₂**). The immediate goal is to exclude a PV₁ proof of the fixed sentence L₂. By [witnessing](results/L/logic.md) and [Z32a](results/Z/cycle32.md) a proof would yield an internally verified selector. [PI-89](proofs/induction65.md) explains exactly where nonproof would transfer. Neither target follows just from multiplicity of errors.

Keep native v1 throughout. Use the complete marked encoding of length m, all 36 rows per live state, exact widths, the original alphabet, two ternary work tapes with hidden origins, all positive SAT words and any satisfying answer. Charge every update through the inclusive Q(n)=(n+2)², including output. Prove any claimed speedup in this model. Keep output length, polynomial degree and bit costs explicit.

**First deliverable.** Before designing another amplifier, give each proposed independence argument the following hypotheses one at a time. Use separate rows in a written comparison. Each row should state the input, the allowed choice of answers, the step that uses the extra power, and the first unproved inference.

| Hypothetical grant | Exactly what can be used |
|---|---|
| PB ⇒ Many under the assumed refuter | For every valid e and unary k, k distinct missed formula words with witnesses through one fixed polynomial in m+k. No selection algorithm is supplied. |
| Uniform batches | One deterministic FP algorithm returning such a batch on every valid input. Account for how it is called and how a particular refuter's code is used. |
| Verified batches | Additionally a PV₁ proof of universal correctness for the algorithm. Identify an internal instance, proof operation or model argument unavailable from external correctness alone. |

A useful implication could yield a uniform solver on arbitrary SAT seeds or a contradiction inside an appropriate model. If the strongest grant still leaves the argument without a route to either goal, shift the effort to that missing implication. Do not assume the grants in any unconditional result.

**H207-ADVICE.** Independently prove or refute the [review observation in §3](STRATEGIC_REVIEW.md) adapting [PI-81](proofs/ascent57.md) to Many ⇔ FP/poly batch selection. Use [PI-118](proofs/unknown95.md) for the query. Audit distinct raw versions, arbitrary satisfying answers, the order of the row and column quantifiers, advice containing witnesses, empty lengths and all (m,k) splits at one input length. Check repository precedents. The observation awaits review and is outside the ledger. Even a positive audit leaves a uniformity question.

## Parallel investigations

### 35% · H207-UNIFORM · Exploit the actual refuter

Fix one hypothetical externally correct R, its code and polynomial bound. The case ¬PB would already exclude R. In the PB case, try to use the computation of R on constructed programs to decide SAT on **arbitrary** seeds. Specify how the actual answers or histories lead to a witness, including recoding, restarts, access and the total degree. Compare [PI-7](proofs/menus.md), [PI-90](proofs/intervals69.md), [PI-116](proofs/walk92.md) and [D5-C](results/D/cycle5.md). A reduction winning against all consistent legal replies in populated windows would also imply NP = coNP. That consequence alone is compatible with our assumption as far as this program establishes. Identify where a proof uses R instead of arbitrary legal replies. Never infer a uniform algorithm from advice.

### 35% · H207-LOGIC · Use internal correctness

Run two attacks independently. In bare T=PV₁, try to construct the semantic sparse intervals required by [PI-119](proofs/bands97.md) for one common table. Audit [L99](results/L/cycle99.md) on successor-closed cuts and extensions. Separate the additional EF exclusions for T+Dec. Alternatively attack [Z87b](results/Z/cycle87.md)'s T-verified ePK proof generator for one fixed unseeded candidate at all unary widths. Test the step against proof recoding, candidate changes, [L197](results/L/cycle197.md)'s checked fallback and [Z199b](results/Z/cycle199.md)'s normalized selector. State whether the argument uses the proof or would also exclude external FP.

### 20% · H207-CUT and H207-COVER · One joint repair experiment

Try to repair the actual normalized reply S(e) using [PI-166](proofs/join206.md). First show how the actual guarded list is obtained. Protect every old success used in the [Z199b](results/Z/cycle199.md) comparison, including auxiliary words. PI-166 protects only through b. Give noncircular bounds on b, the new marked length M, k ≤ min(m,M)^a for fixed a, and the comparison horizon. If repeating, keep all sizes within one polynomial in the original parameters. A lost success is never an additional miss of e. A new miss or batch still needs a use in the first deliverable.

For cuts and costs read [PI-164](proofs/rewind201.md), [X201](results/X/cycle201.md), [A198](results/A/cycle198.md), [A202](results/A/cycle202.md), [E192](results/E/cycle192.md) and [R193](results/R/cycle193.md). For correction on the same words read [PI-165](proofs/autarky205.md), [R205](results/R/cycle205.md), [X206](results/X/cycle206.md), [G194](results/G/cycle194.md), [G203](results/G/cycle203.md) and [X204](results/X/cycle204.md). Check [PI-163](proofs/alias196.md) and [X196](results/X/cycle196.md) against any proposed broad release. Require actual cost savings, witness recovery or a proved obstruction to this comparison. [D101](results/D/cycle101.md), [D195](results/D/cycle195.md) and [X200](results/X/cycle200.md) explain why optimizing public suffixes again has low priority.

### 10% · H207-PARITY · One adjacent result

For [PI-83](proofs/collection61.md) at n² gates, target u=ceil(n^(3/4)) freely chosen answers with the original grants. Bound the loss from discarded binary pivots by o(u), replace that estimate, or prove a limitation of the proposed encoding. Check [PI-91](proofs/local69.md)'s different grants. Report this as a separate collection problem over the parity theories. It supplies no single-challenge transfer by itself.

## Execution and reassessment

Use all eight roles in waves, with the PI pursuing an independent proof and integrating the grant comparison. Start D on the actual R, L on models and X on adversarial review. Fill openings with Z on proof generation, A on advice and uniform costs, R on witness recovery, E on the protected horizon and G on geometry and the parity endpoint. Have two people independently check H207-ADVICE. Reassign stalled work promptly.

After Cycle 211 write a decision for each track. Which grant sufficed, which step still fails, and what evidence warrants another cycle? Reduce amplification work if no credible use of even verified batches has emerged. Continue through 216 and beyond while progress warrants. Record removed hypotheses, stronger bounds, counterexamples or new implications. Preserve all prior work, distinguish proposed and audited claims, update the paper and records, inspect rendered pages and verify a fresh package by clean extraction, checksums, transcript and rebuild.

## Restart prompt

> Resume ATG at Cycle 207 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md`, `atg/CYCLE_207_HANDOFF.md` and `atg/STRATEGIC_REVIEW.md`. Follow the reading list and verify the revised edition 27 handoff before editing. Activate all eight roles at maximum concurrency in waves.
>
> Work backward from P ≠ NP ⇒ NoRef₂ and P ≠ NP ⇒ PV₁ ⊬ L₂. Give 35% to exploiting the actual uniform FP refuter, 35% to direct PV₁ nonproof, 20% to PI-166 repair with ATG and Z199b, and 10% to PI-83’s n^(3/4) parity collection endpoint.
>
> First test what follows if granted Many, then a uniform FP batch selector, then a PV₁-verified one. Independently audit the proposed Many ⇔ FP/poly batch equivalence. If even verified batches yield no route to a contradiction, redirect effort to the missing implication. Preserve the exact inclusive native v1 clock and distinguish advice, uniformity and verified correctness.
>
> Run Cycles 207–216 autonomously. Reassess after 211 and continue while progress warrants. Independently challenge central claims, preserve prior work, update the records and verify a fresh continuation package. Report which proof obligations were eliminated and what still separates us from each independence goal.
