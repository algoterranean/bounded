# ATG · Cycle 50 handoff

**Internal brief after Cycle 49 · superseded within edition 10 by [the Cycle 51 handoff](CYCLE_51_HANDOFF.md)**

Cycle 50 ran before release. The instructions and 362-row checkpoint below record the intermediate state only. Use the current handoff to check the delivery.

Read [status](RESEARCH_STATUS.md), [report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) especially §§69–90, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [questions](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [sources](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). All roles receive the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), proofs, reports and tools. Check branch and local changes, then run from atg before editing

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Preserve the first 362 ledger rows byte for byte, all earlier proofs, reports, baseline and archives. Append fresh claim IDs and use a new archive name in package.py. After changes, repeat the tests, rebuild the paper and compare with a separate clean extraction. A matching transcript checks finite diagnostics and selected Lean lemmas. It cannot certify the model theory.

## What is settled here

The [previous guide](CYCLE_44_HANDOFF.md) asks for cofinally many correct total SAT devices. [PI-53](proofs/robust44.md) and [PI-54](proofs/total44.md) supply this in a T₀ model, including at n² gates. [PI-55](proofs/near45.md) lowers the cofinal budget. [PI-56–58](proofs/intervals46.md) give all-large models above exponent two, both extension directions and arbitrarily late alternation. [PI-59–61](proofs/native48.md) reach real native intervals and give stronger bounds under a fixed occurrence cap. The primary aim remains an ascent in logical strength. Repeating the same result with a slightly smaller size factor has lower priority.

## First tests

1. **V⁰(2).** Parity of a whole pool is already a permitted query. Find a replacement for PI-53 against full AC⁰[2] or a model argument avoiding such an editor. Test a preservation statement for two oracle calls first. [G44](results/G/cycle44.md) blocks only bounded parity probes on its selector family. Keep the original single challenge separate from any list version.
2. **Aggregation.** Write a bounded formula asking for a simultaneous vector of evaluations on every represented list of ≤n inputs to a chosen solver. Compare with a list of their satisfying assignments and with granting evaluations to arbitrary circuits. PI-54 handles a standard finite number of calls per fragment. One list can contain many provably distinct satisfiable formulas. Prove an obstruction to the present slot count or replace it. Use [Z44](results/Z/cycle44.md) and the omission of prefix parity as a falsification test.
3. **H50-QUAD.** For unrestricted v1, is T₀ + U₂ consistent? Here U₂ means an internal threshold above which every admissible length has some n²-gate circuit with complete evaluations and exact internal SAT decisions. Its negation is infinitely often hardness. [PI-56](proofs/intervals46.md) needs cd<k with c>2 and d>1. Letting the constants approach their limits does not work. Even the proposed [X48c](results/X/cycle48.md) with β=1/d and local cost exponent above 1+β would require k>d+1 after padding. Try a shared circuit handling variable key lengths without paying the entire next size in gates, or a provable lower obstruction. Track bare V⁰ separately if the model argument requires nonuniform names.
4. **H40-SQUARE.** See [Cycle 40](CYCLE_40_HANDOFF.md). Seek one native table answering every shorter challenge through a fixed positive multiple of its squared raw length, in the negative formulation. Intervals with holes or only near-linear reach leave this open. Keep the original quadratic deadline and exact table bits. Separate positive success traces, nonexistence of negative witnesses and full halting decisions.

## Allocation

Run three workers alongside the PI if four slots are available, filling vacancies immediately. Begin with G, E, R and then L, X, D, A and Z. Exchange lemmas on the second pass and use independent adversarial review before integration.

| Role | Concrete test |
|---|---|
| G | Find a geometry permitting simultaneous edits against nonlinear parity gates. Stress-test row-distance bounds under adaptive changes. |
| E | Audit the growing-cap [X49b](results/X/cycle49.md), then attack adjacent native intervals without an uncharged preprocessing tape. |
| R | Test mixed slopes on actual nested replies in [R44](results/R/cycle44.md). Seek one selected challenge hit without extra reports. |
| L | Audit the diagram embeddings on alternating bounded quantifiers. Compare a vector of evaluations with collection of assignments. |
| X | Challenge speculative branches, uniformity in stale oracle replies and any claim of all-large coverage at exactly two. |
| D | Force a selected label to use a hard seed or find an explicit counterstrategy to the splicing approach under P ≠ NP alone. |
| A | Develop the list obstruction under arbitrary reuse, distinguishing explicit lists from online dialogue and nonuniform advice. |
| Z | Test new collection axioms against V⁰(2), VTC⁰, VNC¹, VL, VNL, TV⁰ and a specified PV₁ translation. Keep both polarities separate. |
| PI | Prioritize the parity step and aggregation. Integrate the unrestricted gate and machine bounds only on their stated domains. |

## Restart

> Resume ATG at Cycle 50 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md`, `atg/CYCLE_50_HANDOFF.md`, the integrated report, revised paper and supporting records. Verify edition 10 before editing and activate all eight roles at maximum concurrency in waves. Keep the ascent toward PV₁ primary and P ≠ NP ⇒ NoRef₂ ultimate. Audit PI-53–61. Prioritize the parity step, aggregation for designated devices, H50-QUAD and native H40-SQUARE. Continue through multiple cycles while progress warrants. Independently review central claims, preserve prior work and verify a fresh continuation package.
