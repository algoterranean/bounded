# ATG · Cycle 92 handoff

**Edition 17 · completed through Cycle 91 · 22 December 2026 · branch atg**

## Before editing

Check branch and working tree. Use this copy or `ATG_Continuation_2026-12-22_v17.zip`. The paper has 173 pages and the ledger has 739 entries. Run from `atg/`.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§139–172, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give every role the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), complete papers, proof records, reports and verification tools.

## Prior work check

Search across the repository before committing a cycle to a candidate theorem. Start with `doc/RESULT.md`, `doc/PROVED-RESULTS.md`, `doc/plan/tensor_pv1/00_PLAN.md` and `doc/paper/pv1/README.md`. These paths are relative to the project root. The ATG archive contains the ATG records only. The older material is in the parent repository at commit `1e3b25b0`. If only the archive is available, continue the mathematics and mark repository comparison pending.

| Topic | Read in the parent repository | Compare explicitly |
|---|---|---|
| Fixed clocks | `doc/plan/pv1_fixed_clock_speedup.md`, `doc/paper/pv1_fixed_search.tex` | Separate a named solver, an external family of fixed-clock assertions and one sentence quantifying over all programs at exponent two. |
| Proof complexity | `doc/plan/tensor_pv1/84_CONSERVATION.md`, `doc/plan/tensor_pv1/298_LENGTH_FILTER.md`, `doc/paper/pv1/successful-sat-traces.tex`, `doc/paper/pv1/shortest-ef-refutations.tex` | Check the conserved formula class, proof syntax, proof length, uniform construction and who verifies the generator. These are comparison points. Their applicability to PI-99 must be proved. |
| Replay and clocks | `doc/plan/pv1_adaptive_replay_obstruction.md`, `doc/plan/tensor_pv1/01_TARGETS.md`, `doc/plan/tensor_pv1/05_STRATEGIES.md`, `doc/paper/pv1/conditional-independence.tex` | Read Paper 5, especially Theorem 1 and the padding comparison. Identify which party supplies the record, when the run ends, and whether the program is fixed. |

**PI-97 is an independent reproduction in the v1 presentation.** The December 14 note already gives universal replay and the unary-generated model. Paper 5 records the conditional independence argument. The earlier presentation uses degree 1+ℓ(m) and an explicit history to first halt. ATG uses binary k and a supplied successful prefix. In both models a nonstandard degree absorbs a separate polynomial for each generator. The program produces genuine answers. This leaves fixed L₂ open. Do not count another proof with that same mechanism as progress on the fixed clock.

Each report should name its closest earlier argument, give its exact quantifiers and hypotheses, and state what changes mathematically. Compare the source proofs and relevant external literature before claiming novelty. Mark reproductions, substantive extensions, failed transfers and unresolved comparisons separately. Reassign duplicated work to the first unproved step.

## Co-primary research

**Keep the target fixed.** Seek P ≠ NP ⇒ PV₁ ⊬ L₂ for ordinary [v1](results/Z/cycle32.md). The selector receives the entire table, chooses an uncapped positive pair, and must exhibit failure for any verifying output through the inclusive (n+2)² update. P ≠ NP supplies standard truth. Excluding every FP selector would establish the stronger NoRef₂. No Cycle 85–91 result settles either question.

### H92-GEOMETRY · actual answer relations

Read [R12a](results/R/cycle12.md), [R86](results/R/cycle86.md), [PI-112](proofs/residual87.md), [E88](results/E/cycle88.md), [D90](results/D/cycle90.md), [PI-109](proofs/seeds86.md), [PI-110](proofs/capacity86.md), [PI-114](proofs/actual89.md), [R90](results/R/cycle90.md), [E91](results/E/cycle91.md), [PI-115](proofs/local90.md) and [R91](results/R/cycle91.md). Start from one actual verified miss, using all possible assignments. Compare the rank of the exterior probe matrix with the optimized cost C(S) on successful seeds. They measure different relations. The probes need not be compatible with one another.

Seek a proof-driven construction of one representation accessible to the native replay emitter for which the established rank, cost or separating-code threshold is violated. Try a uniform partial assignment map retaining a solution despite the selector's choice, or an order derived from the proof with a low mixed-signature cost. Charge finding the map, every access to program rows, repeated computations, message length and precomputation. A proof held by the external analyst is unavailable to the native program unless compiled or communicated. The chosen answer hardwired into a constant map is inadmissible as an uncharged description.

### H92-PROOF · exact internally checked proof generation

Read [PI-89](proofs/induction65.md), [PI-99](proofs/catalogue75.md), [PI-108](proofs/certificates84.md), [L85](results/L/cycle85.md), [Z87](results/Z/cycle87.md), [L89](results/L/cycle89.md), [A85](results/A/cycle85.md), [X89](results/X/cycle89.md) and [A90](results/A/cycle90.md). Audit Z87b from the model extension lemma and the actual graph translation. The target is to preclude **every** PV₁-verified printer for one fixed unseeded catalogue entry at every exact state count. Each proposed printer may fail in a different model. A standard lower bound against all printers would be stronger. Allow changing the candidate when removing the custom checker. Do not assume universal conservation from full bounded arithmetic.

Try a cost argument for formula contents, proof generation or verification that survives the three-live-line conversion. The harmless conjunct alone can force the third line. Neither the tree schedule nor a failing alias excludes a different derivation. Independently keep open the construction of a model containing a perfect quadratic program.

### H92-SHARING · representation changes

Read [PI-2](proofs/rigidity.md), [G85](results/G/cycle85.md), [E86](results/E/cycle86.md), [PI-111](proofs/nonlinear87.md), [G88](results/G/cycle88.md), [PI-113](proofs/recoding88.md), [D87](results/D/cycle87.md) and [X86](results/X/cycle86.md). Test any invariant against the removable proof annotations, one-scan implementations, cheap reversible guards, and the distinction between an arbitrary answer and a second one. R91c separates local-gate distortion from invariance. Investigate which families of coordinate maps can be rerun at low cost. Keep the field, cut, resources, copies, allowed transformations, probability model and precise relation explicit.

## Assignments and review

| Role | First task |
|---|---|
| G | Extend the geometric comparison across coordinate systems. Test both original four-site controls and the relation used by PI-115. |
| A | Attack the cost of the proof contents or printer after optimal scheduling. |
| L | Independently check Z87b and try a bare proof obstruction without TT. |
| E | Audit the sequential costs of R91 and extend to additional patterns of reuse. |
| X | Seek counterexamples to the strongest proposed transfer and reconstruct all key proofs. |
| R | Force a recoverable representation on a selected challenge with all possible answers. |
| D | Use the certified selector to obtain a deterministic algorithm for arbitrary SAT or isolate the missing premise. |
| Z | Test fixed-entry preservation and alternative models. Keep variable clocks separate. |

Start G, A and L alongside the PI with four slots, then fill each opening with the remaining roles. Keep the prior effort targets of 30% ATG foundations and execution, 25% geometry of proofs, 25% direct nonproof, 10% witness recovery and 10% adversarial review. The PI should independently attack the transition from a verified printer to an accessible representation. Exchange findings, reassign failures, and independently audit every result before central use. The variable-clock and exact device questions of [Cycle 85](CYCLE_85_HANDOFF.md) remain secondary.

Append fresh IDs and preserve old proof records. Update all guides, reports, ledger, graph, failures, literature, log, LaTeX and PDF. Verify a new archive from a clean extraction including the full transcript and PDF rebuild.

### Restart prompt

> Resume ATG at Cycle 92 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_92_HANDOFF.md`. Verify edition 17 before editing. Activate all eight roles at maximum concurrency in waves.
>
> Keep arithmetic tensor geometry and direct PV₁ nonproof co-primary. Test whether a certified selector forces a low-cost representation of the entire satisfying relation on one actual replay challenge, using PI-112, PI-115 and R91. Independently attack Z87b’s PV₁-verified ePK printer for fixed quadratic L₂. Keep P ≠ NP ⇒ NoRef₂ as the stronger objective.
>
> Run multiple cycles autonomously. Review the proofs independently, check repository and literature precedents, record counterexamples, preserve previous results and verify a fresh continuation package. Treat PI-97 as a reproduction.
