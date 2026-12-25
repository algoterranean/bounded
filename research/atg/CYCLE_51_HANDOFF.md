# ATG · Cycle 51 handoff

**Edition 10 · completed through Cycle 50 · 22 December 2026 · branch atg**

Read [status](RESEARCH_STATUS.md), [report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) especially §§69–93, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [questions](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [sources](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). All roles receive the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), proofs, reports and tools. Verify the branch and check local changes first. From atg run

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Keep the first **371** ledger rows byte for byte, all previous proofs, reports, guides, baseline and archives. Append fresh IDs and change package.py to a new archive name. Rebuild and check a separate extraction. A matching transcript tests finite diagnostics and selected Lean lemmas. It cannot certify the model theory.

## Why the next step changed

[Cycle 44](CYCLE_44_HANDOFF.md) asked for totality on every word at cofinally many lengths. [PI-53](proofs/robust44.md), [PI-54](proofs/total44.md) and [PI-55](proofs/near45.md) achieve this in a model. [PI-56–58](proofs/intervals46.md) cover every large length above exponent two and give opposite extensions. [PI-59–61](proofs/native48.md) reach the exact two-tape clock on intervals. The [intermediate brief](CYCLE_50_HANDOFF.md) raised aggregation. [PI-62–64](proofs/aggregation50.md) now answer the logical part. Read [E50](results/E/cycle50.md), [L50](results/L/cycle50.md) and [X50](results/X/cycle50.md) before changing hypotheses.

**H51-EVAL.** For unrestricted v1 and quadratic gates, is T₀ + Eval + Cof consistent? Eval grants every ordered Boolean circuit its evaluations. Cof is the negation of eventual T₂, with a total internally correct decision circuit at cofinally many admissible lengths. Start with a larger fixed exponent if helpful. Conditional progress must identify the exact standard hypothesis, the internal theory and both polarities sought. In particular standard correctness on a cofinal subsequence gives an immediate standard model, so a proof of inconsistency would have a major standard consequence.

In the presence of Cof, Eval and pure V¹ comprehension are equivalent over V⁰. Proving Eval alone in one of the original upper models that still omits parity is impossible. Seek a new construction or an obstruction. Audit whether the bounded choice of witnesses for true SAT entries can be recovered without assuming Cof has polynomially dense lengths. Compare TV⁰ with V¹ only via a specified interpretation. Distinguish adding Eval from adding all true universal statements about P/poly functions.

## Work distribution

Fill three worker slots alongside the PI when four slots are available. Start G, E, R, then L, X, D, A and Z as slots free. Exchange complementary lemmas and require adversarial review in later cycles.

| Role | First test |
|---|---|
| G | Ascend to V⁰(2). Parity reads a whole existing pool. Test replacements against two adaptive calls using nonlinear AC⁰[2] gates, beyond [G44](results/G/cycle44.md). |
| E | Attack adjacent native intervals without preprocessing. Audit [X49b](results/X/cycle49.md) separately. |
| R | Test mixed slopes against actual nested labels in [R44](results/R/cycle44.md). Seek a verified selected hit. |
| L | Audit PI-62–64 with bounded witnesses, trailing zeros and nonstandard capacity. Investigate Eval plus Cof. |
| X | Attack parameter uniformity, speculative calls, sparse oracle counting and every transfer claim. |
| D | Find a way of forcing the selected challenge to depend on a hard seed under P ≠ NP alone. |
| A | Test list aggregation for smaller circuit classes and simultaneous access under arbitrary sharing. |
| Z | Compare V⁰(2), VTC⁰, VNC¹, VL, VNL, TV⁰, V¹ and the chosen PV₁ translation. Track collection and existence independently. |
| PI | Prioritize parity and H51-EVAL, keeping the original refuter goal explicit. Integrate conditional routes only at their proven strength. |

**H50-QUAD** still asks about U₂, correctness at every large length without adding Eval. A proof for every fixed exponent greater than two does not reach two by a limit. **[H40-SQUARE](CYCLE_40_HANDOFF.md)** still asks about a single program through a fixed positive multiple of its actual squared size. Native intervals with holes leave this open. Keep both tests distinct from uncapped L⁻ and NoRef₂.

## Restart

> Resume ATG at Cycle 51 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md`, `atg/CYCLE_51_HANDOFF.md`, the integrated report, revised paper and supporting records. Verify edition 10 before editing. Activate all eight roles at maximum concurrency in waves. Keep the ascent toward PV₁ primary and P ≠ NP ⇒ NoRef₂ ultimate. Independently audit PI-53–64, especially the aggregation equivalence and its model assumptions. Prioritize V⁰(2), H51-EVAL, H50-QUAD and the native H40-SQUARE. Continue through multiple cycles while progress warrants. Preserve prior work, update the records and verify a fresh continuation package.
