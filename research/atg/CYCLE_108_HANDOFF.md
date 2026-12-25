# ATG · Cycle 108 handoff

**Edition 19 · completed through Cycle 107 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v19.zip`. The paper has 199 pages and the ledger has 871 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§173–198, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

## Prior work check

Search across the repository before committing a cycle to a candidate theorem. Start with `doc/RESULT.md`, `doc/PROVED-RESULTS.md`, `doc/plan/tensor_pv1/00_PLAN.md` and `doc/paper/pv1/README.md`. These paths are relative to the project root. The ATG archive contains the ATG records only. The older material is in the parent repository at commit `1e3b25b0`. If only the archive is available, continue the mathematics and mark repository comparison pending.

| Topic | Read in the parent repository | Compare explicitly |
|---|---|---|
| Fixed clocks | `doc/plan/pv1_fixed_clock_speedup.md`, `doc/paper/pv1_fixed_search.tex` | Separate a named solver, an external family of fixed-clock assertions and one sentence quantifying over all programs at exponent two. |
| Proof complexity | `doc/plan/tensor_pv1/84_CONSERVATION.md`, `doc/plan/tensor_pv1/298_LENGTH_FILTER.md`, `doc/paper/pv1/successful-sat-traces.tex`, `doc/paper/pv1/shortest-ef-refutations.tex` | Check the conserved formula class, proof syntax, proof length, uniform construction and who verifies the generator. These are comparison points. Their applicability to PI-99 must be proved. |
| Replay and clocks | `doc/plan/pv1_adaptive_replay_obstruction.md`, `doc/plan/tensor_pv1/01_TARGETS.md`, `doc/plan/tensor_pv1/05_STRATEGIES.md`, `doc/paper/pv1/conditional-independence.tex` | Read Paper 5, especially Theorem 1 and the padding comparison. Identify which party supplies the record, when the run ends, and whether the program is fixed. |

**PI-97 is an independent reproduction in the v1 presentation.** The December 14 note already gives universal replay and the unary-generated model. Paper 5 records the conditional independence argument. The earlier presentation uses degree 1+ℓ(m) and an explicit history to first halt. ATG uses binary k and a supplied successful prefix. In both models a nonstandard degree absorbs a separate polynomial for each generator. The program produces genuine answers. This leaves fixed L₂ open. Do not count another proof with that same mechanism as progress on the fixed clock.

Each report should name its closest earlier argument, give its exact quantifiers and hypotheses, and state what changes mathematically. Compare the source proofs and relevant external literature before claiming novelty. Mark reproductions, substantive extensions, failed transfers and unresolved comparisons separately. Reassign duplicated work to the first unproved step.

## Co-primary tests

Keep T=universal PV₁, E=T+Dec, U=T+¬Dec separate. Take every valid marked program including arbitrary useless states and the actual raw CNF length n. The last update (n+2)² counts. Any verifying assignment suffices. Neither P ≠ NP ⇒ T ⊬ L₂ nor the stronger P ≠ NP ⇒ NoRef₂ is known here. Check [Z32a](results/Z/cycle32.md), [PI-89](proofs/induction65.md), [Z87b](results/Z/cycle87.md) and [A97c](results/A/cycle97.md) before changing proof or program syntax.

### H108-TIME · gain the last strip

Read [D94](results/D/cycle94.md), [PI-118](proofs/unknown95.md), [D97c](results/D/cycle97.md), [A99](results/A/cycle99.md), [E100](results/E/cycle100.md), [D101](results/D/cycle101.md), [G102](results/G/cycle102.md), [X102](results/X/cycle102.md) and [E104](results/E/cycle104.md). The tag simulator may lack 2h(n+2)−h² updates at the tagged length n. Remove this loss at Q itself. A universal recompiler may exploit an alternative satisfying answer. It need not reproduce dead data. Test two moving work heads with one rarely leaving a recent interval, charging a cache refill, and try combining implementations on one common word. Check long monotone input sweeps and a useless moving head. Separate PB, Many, an FP generator and a T-verified generator.

### H108-GEO · force a cheap cover

Read [R12a](results/R/cycle12.md), [PI-117](proofs/product94.md), [Z96](results/Z/cycle96.md), [G97](results/G/cycle97.md), [G99](results/G/cycle99.md), [corrected R100](results/R/cycle100.md), [PI-120](proofs/splice101.md), [PI-121](proofs/changes103.md), [PI-122](proofs/tags104.md), [R103](results/R/cycle103.md), [A105](results/A/cycle105.md), [G106](results/G/cycle106.md) [D107](results/D/cycle107.md) and [A107](results/A/cycle107.md). Target the charged construction of a sweep covering projected answers on a core actually selected through R100. Charge the ordering, acquisition and installation of every record. Test alternatives to the Horn rule closure and maximal-mask bounds. Check any direct-sum proposal on a single repeated assignment. The centered affine test is sharp. For nonlinear encodings measure the cost of the map itself.

### H108-PROOF · avoid circular use of the polynomial bound

Read [PI-119](proofs/bands97.md), [L99](results/L/cycle99.md), [X100](results/X/cycle100.md), [Z101](results/Z/cycle101.md), [PI-123](proofs/intervals105.md), [L104](results/L/cycle104.md), [X106](results/X/cycle106.md) and [Z107](results/Z/cycle107.md). Try to derive a restriction directly from a verified printer on all program inputs using only P ≠ NP. A route that starts by assuming failure of PB has already excluded T provability of L₂. Failure of Many by itself does not exclude a proof of L₂. The hard-seed hull obstructs old EF records. Do not infer missing batches or an attained maximum rank there. A semantic gap can suffice for T while completion needs more.

### First wave and follow-up

With four slots start G on recoding costs, A on joint sweeps and L on bare T. Refill with E on two moving tapes, X on adversarial review, R on projected recovery, D on the cutoff loss and Z on the verified proof branches. Give every central argument to an independent reviewer. Prefer a counterexample or a genuine algorithm to a change of labels. Record the precise changes relative to the closest repository and literature precedents.

Preserve all previous results, update the running guides, ledger, paper, reports, graph, log, open obligations and controls. Rebuild and inspect the paper. Compare the archive with disk, then reproduce the manifest, full transcript including Lean and the PDF text from a clean extraction.

### Restart prompt

> Resume ATG at Cycle 108 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_108_HANDOFF.md`, verify edition 19 before editing, and activate all eight roles at maximum available concurrency in waves.
>
> Keep arithmetic tensor geometry and direct PV₁ nonproof co-primary. Try to remove D101’s logarithmic input-length shift, force a cheap PI-122 covering computation on an actual selected core, and exploit the two proof branches of PI-123 and L104 without assuming failure of a polynomial bound. Preserve the full inclusive quadratic v1 clock. Seek P ≠ NP ⇒ PV₁ ⊬ L₂ and retain P ≠ NP ⇒ NoRef₂ as the stronger objective.
>
> Run multiple cycles autonomously. Independently review central claims, check precedents and literature, treat PI-97 as a reproduction, preserve prior work, update all records and verify a fresh continuation package.
