# ATG · Cycle 78 handoff

**Revised edition 15 · completed through Cycle 77 · 22 December 2026 · branch atg**

This revision sets the next priorities and records earlier work on PI-97. It adds no theorem. The 151-page paper, 620 ledger rows, prior proof records and original edition 15 ZIP remain intact.

## Before editing

Confirm branch `atg` and inspect the working tree. Use the revised tree or `ATG_Continuation_2026-12-22_v15_handoff.zip`. The original `_v15.zip` has different guides and its own manifest. Run these checks from `atg/` in the same copy you will work on.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§118–150, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

## Prior work check

Search across the repository before committing a cycle to a candidate theorem. Start with `doc/RESULT.md`, `doc/PROVED-RESULTS.md`, `doc/plan/tensor_pv1/00_PLAN.md` and `doc/paper/pv1/README.md`. These paths are relative to the project root. The ATG archive contains the ATG records only. The older material is in the parent repository at commit `1e3b25b0`. If only the archive is available, continue the mathematics and mark repository comparison pending.

| Topic | Read in the parent repository | Compare explicitly |
|---|---|---|
| Fixed clocks | `doc/plan/pv1_fixed_clock_speedup.md`, `doc/paper/pv1_fixed_search.tex` | Separate a named solver, an external family of fixed-clock assertions and one sentence quantifying over all programs at exponent two. |
| Proof complexity | `doc/plan/tensor_pv1/84_CONSERVATION.md`, `doc/plan/tensor_pv1/298_LENGTH_FILTER.md`, `doc/paper/pv1/successful-sat-traces.tex`, `doc/paper/pv1/shortest-ef-refutations.tex` | Check the conserved formula class, proof syntax, proof length, uniform construction and who verifies the generator. These are comparison points. Their applicability to PI-99 must be proved. |
| Replay and clocks | `doc/plan/pv1_adaptive_replay_obstruction.md`, `doc/plan/tensor_pv1/01_TARGETS.md`, `doc/plan/tensor_pv1/05_STRATEGIES.md`, `doc/paper/pv1/conditional-independence.tex` | Read Paper 5, especially Theorem 1 and the padding comparison. Identify which party supplies the record, when the run ends, and whether the program is fixed. |

**PI-97 is an independent reproduction in the v1 presentation.** The December 14 note already gives universal replay and the unary-generated model. Paper 5 records the conditional independence argument. The earlier presentation uses degree 1+ℓ(m) and an explicit history to first halt. ATG uses binary k and a supplied successful prefix. In both models a nonstandard degree absorbs a separate polynomial for each generator. The program produces genuine answers. This leaves fixed L₂ open. Do not count another proof with that same mechanism as progress on the fixed clock.

Each report should name its closest earlier argument, give its exact quantifiers and hypotheses, and state what changes mathematically. Compare the source proofs and relevant external literature before claiming novelty. Mark reproductions, substantive extensions, failed transfers and unresolved comparisons separately. Reassign duplicated work to the first unproved step.

## Ordered research priorities

### 1. Direct nonprovability of fixed L₂

Seek **P ≠ NP ⇒ PV₁ ⊬ L₂** for ordinary v1. Use [Z32a](results/Z/cycle32.md), [PI-89](proofs/induction65.md), [PI-94](proofs/fixed72.md), [L72a](results/L/cycle72.md) and [X72](results/X/cycle72.md). Keep the program as input, the challenge uncapped, every verifying answer admissible and the last update at (|F|+2)² inclusive.

A bare proof supplies a PV term r and a derivation of ∀e W_run(e,r(e)). Either show why no such derivation can exist under the stated hypothesis or construct a model of PV₁ + ¬L₂. In the model approach one program must cover every represented positive pair with the actual quadratic clock. A nonstandard program is allowed. The exponent is the numeral 2. Address every implementation of a selector. A counterexample to certification of one alias is insufficient.

Keep **P ≠ NP ⇒ NoRef₂** as the stronger ultimate objective. A proof obstruction may leave an external FP selector intact. Conversely, any construction inside a model of all true universal FP axioms must confront every standardly correct FP selector. Identify which target each argument reaches.

### 2. PI-99 as the leading proof technique

Audit [PI-99](proofs/catalogue75.md), [L72](results/L/cycle72.md), [A73](results/A/cycle73.md), [L75](results/L/cycle75.md) and [A76](results/A/cycle76.md) against the sources above. Rebuild the passage from a correctness derivation to uniform generation of extended Frege proofs for a fixed catalogue prefix. Keep the program common and the computation tapes free. Fix the prefix before quantifying over lengths.

Test whether the generator's syntactic correctness can be certified without the true deterministic unary premises TT. Alternatively seek an obstruction to **every** uniform generator for **every** fixed prefix. Distinguish bare PV₁, PV₁ + TT and PV₁ plus true unary NP totalities J. In the J variant the fallback pair is fixed for all programs at that length and the rival trace remains universally checked. Separate polynomial proof size from polynomial-time production. Record the exact implication obtained for L₂.

### 3. PI-95 and a full deadline

For [L*](proofs/clocks73.md) the response must have length exactly (n+2)^k. A model of ¬L* must supply a successful full clock even for trivial positives. Determine whether the nonstandard-exponent argument can survive that requirement. Check [PI-96](proofs/dialogue73.md), [D73](results/D/cycle73.md) and [R73](results/R/cycle73.md) before attempting the third proposal or a bound covering all finite strategies. Excluding three proposals alone would still leave longer strategies open.

A proof of L* implies a proof of L₂ by specialization. Nonproof of L* alone does not imply nonproof of L₂. Paper 5's padding test fixes one machine. L* quantifies over all machines. The earlier missing-timeout argument for complete failure records places the burden on the opposite side. Keep [PI-97–98](proofs/prefix74.md), [PI-100](proofs/floors76.md) and [PI-101–102](proofs/stretches77.md) available as controls. Reopen them when there is a concrete transfer to one of the three priorities.

### Secondary parallel work

Continue [H78-DEVICE](results/X/cycle75.md) at exactly n² gates and ceil(√n) freely chosen submissions. Review [G74](results/G/cycle74.md) and [G76](results/G/cycle76.md). Account for internal wires, current decisions and the cost of conditional installation. Keep uncapped L⁻, single-challenge parity, H40-SQUARE and H50-QUAD separate.

## Assignments and review

| Role | First task |
|---|---|
| L | Derive the exact bare PV₁ proof obligation for L₂ and test the earlier conservation argument against it. |
| X | Independently audit PI-99 and proposed fixed-clock countermodels. Check quantifier order, free tapes, aliases and prior work. |
| Z | Compare PI-95 with Paper 5 and test full-clock models with arbitrary program codes. |
| D | Derive a direct contradiction from a certified refuter under P ≠ NP alone. Isolate any step needing a stronger hypothesis. |
| R | Attack the actual selected quadratic challenge, allowing any satisfying answer. Check the boundaries of R73. |
| A | Separate uniform proof production, proof size and TT certification. Cross-check the common pair under J. |
| G | Investigate the exact device endpoint and any independently justified link to the fixed proof obstruction. |
| E | Audit native execution costs and full clocks. Review the device construction independently. |

Start L, X and Z alongside the PI with four available slots. Fill openings with D, R, A, G and E. Use the maximum available concurrency. The PI should pursue a direct fixed-clock argument during the audits. Run multiple cycles, exchange complementary findings and reassign stalled roles. Require independent adversarial review of central claims.

Preserve earlier records and use fresh claim IDs. Update the paper, reports, ledger, dependencies, counterexamples, literature, log and next handoff. Use a new archive name. Verify its manifest, reproduce the Lean-enabled transcript from a clean extraction and rebuild and inspect the paper.

### Restart prompt

> Resume ATG at Cycle 78 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_78_HANDOFF.md`. Verify the revised edition 15 handoff before editing. Activate all eight roles at maximum concurrency in waves.
>
> First, seek P ≠ NP ⇒ PV₁ ⊬ L₂ for the fixed quadratic v1 clock. Second, audit PI-99 against the earlier work in `doc/` and exploit what a correctness proof adds beyond an FP refuter. Third, test PI-95’s full-clock formulation. Keep P ≠ NP ⇒ NoRef₂ as the ultimate objective.
>
> Treat PI-97 as a reproduction. Check repository precedents and external literature before claiming novelty. Run multiple cycles autonomously, independently review central claims, preserve prior work, update the records and verify a fresh continuation package.
