# ATG · Cycle 36 handoff

**Last completed cycle 35 · edition 7 · branch `atg`**

Keep the ascent to PV₁ as the primary method. The ultimate question remains **P ≠ NP ⇒ NoRef₂**. The [old guide](CYCLE_32_HANDOFF.md) records the pre-Cycle 32 questions. H32-PAR has since been proved. [Status](RESEARCH_STATUS.md) has the current restart prompt.

## Verify and resume

1. Check the branch and working tree. Before editing, run the following from the directory containing this file. Compare against this release's transcript, including the six Lean files. A PDF rebuild can change metadata, so use a copy for that test.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

2. Read [the integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) especially §§42–58, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open questions](OPEN_PROBLEMS.md), [failed routes](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Give each role the paper, [common contract and work orders](baseline/Track_A/WORK_ORDERS.md), [claim template](baseline/Track_A/CLAIM_TEMPLATE.md), verification suite, relevant reports and this guide. Preserve all baseline files, old archives and the first 230 ledger rows. Append decisions with new IDs.
3. Run all eight roles at maximum concurrency. With three workers, begin G, E, R and fill vacancies with L, X, D, A and Z in that order. The PI independently works on the first problem throughout. After independent work, exchange proofs and assign new reviewers. Reallocate when a proof fails. Budget approximately 50% hierarchy, 30% geometry, 20% direct selector work across cycles.

## What to keep fixed

Use [L22](results/L/cycle22.md) with marked words, v1 defaults including invalid programs, inclusive T=(n+2)², and any satisfying output. The single-challenge statements impose no minimum length or cap. L⁺ supplies a full failing execution. M_f supplies a prefix and rules out all successful executions. L⁻ asks for a good pair with no successful execution. Under P ≠ NP all three are true for the indicated demands, so soundness excludes proofs of their negations. The remaining issue is positive provability. Separate each bare theory from its extensions by true axioms and nonuniform functions.

The superscript ∞ adds **∀b** after the program and requires **n≥b**. An eventual statement instead concerns all sufficiently large **programs**. In [Q(N,s)](proofs/boundary.md), for a raw m-bit table require no positive trace for n≤N(m). Above that cutoff require a prefix through min(T,N(m)+2+s(m)). Always test all successful runs at T. Use Q to diagnose what work the trace requirement performs. Keep the distinction between ∀E(A_E → B_E) and (∀E A_E) → (∀E B_E).

## Cycle 36 · Test what survives when continuation is available

**First problem.** Attack uncapped L⁻ over bare V⁰ via the [L28a success-only dialogue](results/L/cycle28.md). A counterstrategy must answer every legal attempt of a fixed strategy in a single finite play, including its longest output. Alternatively produce a winning dialogue **with internal correctness**. The [PI-34 model](proofs/boundary.md) already has explicit long negative witnesses on its designated codes. It cannot do this job unchanged.

**H36-PATH · open investigation.** Fix the [X26c](results/X/cycle26.md) near-square cutoff with a specified provably total definition. First check its internal bounds. Test whether the pointwise implication to Q with s=h(m+2) implies Path₁ at this cutoff. Here h is bit length. [PI-41](proofs/paths.md) proves the converse reduction at cutoff zero only. A lookup trie of polynomial size cannot solve a near-square interval by enumeration. An admissible alternative is a model satisfying the comparison but omitting paths. For the **closed** implication, test whether the extra hardness in X35g can be removed. Check [D28b](results/D/cycle28.md) before asserting any such result.

**Parity in parallel.** Attack the original L⁺, M_f or L⁻ over V⁰(2) using [L32](results/L/cycle32.md). A variable table computing majority regardless of input works for a forced floor. For the original problem explain how to block very short replies without assuming a short SAT solver. A failure of the proof technique is useful when accompanied by an explicit selector or obstruction.

## Assignments and acceptance tests

| Role | First task | What would count |
|---|---|---|
| G | Generalize [G32](results/G/cycle32.md) to changing partitions or nonlinear discrepancy. | A bound for distance to the full satisfying set after permitted representation changes, tested against the 37-state solver. |
| E | Replace the lookup portion of [PI-41](proofs/paths.md) or show a lower bound on the proposed replacement. | Charge states, all preprocessing, wall moves and success tableaux through T. Separate true runs from provable ones. |
| R | Remove the fixed affine-list hypothesis from [R32](results/R/cycle32.md) on actual calls. | A verified hit or violated structural condition on one actual table. Use the corrected device budget. |
| L | Analyze uncapped L⁻ using L28a and the pointwise versus closed distinction. | A complete legal transcript, certified strategy, or a new nontrivial limitation. Check the graph for N first. |
| X | Independently attack PI-34 and PI-41, then review H36-PATH and the parity route. | Test whether auxiliary closure, variable input lengths or circular uses of L⁻ give spurious conclusions. |
| D | Exploit [D28a and D28b](results/D/cycle28.md) without adding robust hardness. | A uniform SAT consequence of success-only strategy failure, or a precise blocking construction. Obtain a separate review of D32a. |
| A | Obtain independent review of [A32a,b](results/A/cycle32.md) and test reuse across groups. | A group-rank bound after preprocessing or a concrete high-reuse counterexample. Count the full payload. |
| Z | Compare Path₁, longer path schemes, V⁰(2), VL and the specified [PV₁ translation](results/Z/cycle32.md). | Identify a transfer that preserves the challenge quantifiers or a separating model. No strictness by assumption. |

## Cycles 37–38 and beyond

* In 37 exchange the best constructions. Have a separate reviewer reconstruct both quantifiers and resource costs before incorporating a lemma into the central argument. If paths defeat an approach, try a success-only argument using the actual returned satisfying assignment, with no request for arbitrary execution.
* In 38 assess V⁰, V⁰(2), VTC⁰, VNC¹, VL, VNL and TV⁰/VPV through PV₁. Record both polarities, trace grants, geometry and the first failure for each route. Check the presentation of each axiom. Do not assume a strict linear hierarchy or infer nonprovability upward. The [PI-38 diagnostic](proofs/long-failures.md) and [Z32a comparison](results/Z/cycle32.md) already explain why some stronger formulations change the problem.
* Continue if a distinct proof technique, counterexample or independently testable claim is available. Preserve failed arguments. Keep A32a,b and D32a out of the main deductions pending review. Validate sources, all new claims and local links. Update the paper, guides and tests. Choose an unused release name in [package.py](package.py), capture the new verification transcript, build and inspect the PDF, then package and recheck the manifest, tests, prior records and PDF text in a fresh extraction.

### Restart prompt

> Resume ATG at Cycle 36 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_36_HANDOFF.md`, verify the release, and activate all eight roles at maximum concurrency in waves. Keep the ascent toward PV₁ primary and P ≠ NP ⇒ NoRef₂ ultimate. Attack uncapped L⁻ over V⁰, test what survives logarithmic paths, and pursue the original single-challenge question over V⁰(2). Run Cycles 36–38 autonomously and continue while progress warrants. Independently review the central claims, update the research records and verify a fresh continuation package.
