# ATG · Cycle 32 handoff

**Ready to begin Cycle 32 on branch `atg`.** Cycle 31 is the last completed research cycle. This handoff revises the Cycle 30 allocation. The historical [integrated report](INTEGRATED_REPORT.md) and edition 6 paper retain their original conclusions.

## Research direction

Climb toward PV₁ by trying to prove independence of the **same fixed quadratic SAT-search sentence** at successively stronger theories. Learn which operations defeat a proof and which arguments survive. Keep **P ≠ NP ⇒ NoRef₂** as the ultimate computational objective. Use approximately **50%** of research effort on the logical hierarchy, **30%** on geometric arithmetic and ATG, and **20%** on the direct selector problem. These are planning weights across cycles. Adjust to productive leads and document the reason.

The first comparison is **V⁰ versus V⁰(2)**. Work on uncapped L⁻ in bare V⁰ and on the parity extension in parallel. A complete solution at a weaker level is unnecessary before testing the next one.

## Start here

1. Confirm the branch and inspect the working tree. From `atg/` run `shasum -a 256 -c SHA256SUMS.txt`. Capture `python3 -B verify.py --lean` to a temporary file, check success and compare it byte-for-byte with [the recorded transcript](experiments/verification.txt). Resolve discrepancies before overwriting any baseline.
2. Read [status](RESEARCH_STATUS.md), the report above, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [paper](Geometry_and_Independence.tex), especially §§42–49. Give each role the full paper, [common contract and work orders](baseline/Track_A/WORK_ORDERS.md), [claim template](baseline/Track_A/CLAIM_TEMPLATE.md), relevant reports and executable controls.
3. Launch all eight roles at maximum available concurrency. With three worker slots, start G, E and R, then L, X, D, A and Z as slots free. The PI works independently on the logic throughout. Exchange results for review after independent reconstruction. Preserve the original kit, all prior releases, the earlier proofs and the first 192 ledger rows.

## Questions to answer at every stage

Keep [L22's exact syntax](results/L/cycle22.md), marked strings, v1 invalid defaults, arbitrary satisfying outputs and inclusive (n+2)² deadline. L⁺ exhibits a full failing trace. M_f supplies a prefix and excludes every successful trace. L⁻ excludes every successful trace without supplying one. The challenge length is uncapped. Record capped variants separately.

| Question | Required record |
|---|---|
| Can T prove L⁺ or M_f? | State the exact demand, extracted function or dialogue, and the missing step if the implication stops at a circuit upper bound. |
| Can T prove uncapped L⁻? | Check the universal string tail. Separate a standard winning dialogue from a strategy with a certificate provable in T. |
| Which executions can T establish? | Specify whether the grant concerns one fixed machine, every program, or only successful replies from the actual target. Prove any claimed equivalence internally in both directions. |
| Which geometric arguments survive? | Identify the operation that invalidates a previous bound. Test alternative encodings, all assignments, caching, preprocessing, costs of reuse and arbitrary polynomial exponents. |

For each sentence record the proof status of **both polarities**, the standard truth assumption and the theory's soundness separately. A stronger theory may prove something unprovable below it. Do not infer independence upward. Keep bare theories separate from A_u with pure universal truths and T₀ with nonuniform functions. The [D28b](results/D/cycle28.md) consequence applies to the latter.

## Route toward PV₁

This is an investigation order. Verify inclusions and translations for the actual presentations. No strictness is assumed. See [Nguyen and Cook on modular and threshold theories](https://lmcs.episciences.org/2257) and [Cook and Nguyen on the two-sorted theories](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf).

| Stage | Capability to isolate | Discriminating test |
|---|---|---|
| V⁰ | AC⁰ | Preserve [PI-25](results/Z/cycle22.md) for positive evidence. Attack uncapped L⁻ with [L28a](results/L/cycle28.md). |
| V⁰(2) | Parity | Audit H32-PAR below. Try an independence proof for L⁺ or M_f and find the exact step that changes for L⁻. |
| VTC⁰ | Counting | Compare with the [25-state counter](results/Z/cycle28.md). Use [TC28-PMM-R](results/E/cycle28.md) and Z28b as consequences of proofs only. |
| VNC¹ | Boolean formula evaluation | Seek a restricted trace principle implementing the corresponding evaluation axiom. Test whether a parity-resistant construction survives formula evaluation. |
| VL | Deterministic logarithmic space | Simple map iteration can store the point and layer in logarithmic space. Find a test that requires more than following this trajectory. |
| VNL | Nondeterministic reachability | Specify any added reachability axiom explicitly. Keep the target SAT-search machine deterministic. |
| TV⁰ and VPV | Polynomial-time computation | Use [PI-32 and PI-33](proofs/transfer.md). After full trace existence, isolate the missing proof of selector correctness. V¹ agrees on the stated positive proof question. |
| PV₁ or a demonstrated equivalent | Single-sorted target | Translate programs, length and time bounds, challenge and trace quantifiers, failure and the proof predicates actually needed. Establish the directions required for transfer. Matching function classes alone is insufficient. |

## H32-PAR · Unresolved proof obligation

Test over bare V⁰ whether **trace existence for one fixed parity machine on ordered tautology blocks is equivalent to the prefix-parity axiom**, hence gives precisely V⁰(2). Use [Nguyen, §3.3, Definition 3.20 and (3.20)](https://www.cs.toronto.edu/~pnguyen/studies/thesis.pdf#page=47) and [Z28c's encoding](results/Z/cycle28.md).

* Use the two 24-bit words for (x₁ ∨ ¬x₁) and the reversed literal order. Data are in one-based bit six. For x blocks encode X(i) for i < x with absent bits zero. Use assignment 1 except on the empty word, which has the empty answer. Define the graph by bounded-number formulas.
* Specify the exact table, including unreachable scan rows. Candidate machine moves past the left sentinel, carries a phase and one parity bit, toggles on a one at phase six, advances once per data bit and rejects on the right sentinel. Check that every checkpoint 1+24i precedes the halt, including i = x. Audit scan, output, clock, framing and frozen configurations.
* From a trace try to recover P(0)=0 and P(i+1)=P(i) XOR X(i) at the checkpoints. Conversely construct all intermediate phases, state bits and tableau fields from a parity array, including before and after the toggle, via V⁰ comprehension and bounded induction. Account for x different from |X| and the empty string. Avoid using parity implicitly in either reduction.
* Produce a finite serialized-table check against the baseline simulator, an internal proof or a precise obstruction, and independent reviews. A successful equivalence identifies the strength of an axiom. It does **not** settle L⁺, M_f or L⁻. Pursue the separate independence arguments in the same cycle.

## Cycle 32 · Assignments

| Role | First deliverable |
|---|---|
| G | Explain exactly how [G28](results/G/cycle28.md) uses parity. Test a formula-dependent invariant against all public shifts and alternative witnesses. |
| E | Build and test H32-PAR in native v1. Cross-check the counter and interpreter, including the shortest inputs. |
| R | Use [PI-31](proofs/packing.md) to seek an acceptable seed on an actual reply. Test whether a parity-capable dialogue can evade the proposed recovery rule. |
| L | Reconstruct both internal H32-PAR directions independently. Determine the exact witnessing or dialogue principles for the three presentations in V⁰(2). |
| X | Attempt to falsify the proposed equivalence, the strongest independence step and any claim that ordinary success replies simulate freely chosen traces. |
| D | Use [D28a](results/D/cycle28.md) to force useful information from an actual FP refuter even when it changes the formula. Keep P ≠ NP as the only separation premise. |
| A | Test geometric costs against parity, changing lists, disjoint supports and arbitrary reuse. Use [A28](results/A/cycle28.md) to reject false lower bounds. |
| Z | Check the modular-to-counting comparison and the next candidate restricted grant. Begin the exact two-sorted to PV₁ translation audit. |
| PI | Attack uncapped L⁻ over bare V⁰ using success-only dialogues, identify the first step lost with parity and combine surviving techniques. Track the direct NoRef₂ test separately. |

## Cycles 33–34 and continuation

**Cycle 33.** Cross-assign adversarial reviews. Try to repair the first specific failure found in the V⁰-to-parity comparison. If an implication only yields an unknown circuit separation, attempt an alternative model or proof-theoretic route. Carry at least one surviving construction into VTC⁰. Keep the [prior review queue](OPEN_PROBLEMS.md) visible.

**Cycle 34.** Compare the three initial theories using all four questions. Identify which limitations concern presenting an execution and which concern establishing the lower bound after execution is available. Advance the most informative test toward VNC¹ or work through a specific unresolved earlier bottleneck. Record the decision and why.

Continue autonomously while meaningful progress warrants. Require two independent reviews before using a central breakthrough. Save individual reports, full proofs, failed approaches, assumptions and reproducible controls. Update the ledger, graph, log, status, literature, integrated report, paper and next handoff. Choose a new archive name in `package.py` before packaging and verify the clean extraction, exact transcript and rebuilt paper text. Leave the previous archives untouched.