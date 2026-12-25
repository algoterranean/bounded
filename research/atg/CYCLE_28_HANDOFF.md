# ATG handoff for Cycles 28–30

**Ready to start Cycle 28 on branch `atg`.** The last completed research cycle is 27. The baseline is research edition 5 at commit `1f3cc0c7`. Its paper and reviewed results are unchanged. This handoff records the agreed work and one open proof obligation. A claim ID such as PI-28 names an earlier result, not a completed Cycle 28.

## Two parallel investigations

**Primary objective.** Assuming only P ≠ NP, prove that every FP selector R misses on some valid v1 program e, meaning ¬W₂(e,R(e)). The selector sees the entire table and may choose any formula. The program may output any satisfying assignment by the inclusive deadline (n+2)². Charge all preprocessing, retrieval, verification and reuse. Keep arbitrary polynomial exponents in scope. Continue the [V⁰ negative-only work](proofs/dialogue.md) as a separate source of techniques.

**Three-cycle VTC⁰ investigation.** Test how far the [V⁰ trace result](results/Z/cycle22.md) extends when witnesses have threshold counting. Start with the full trace L⁺. Record separately any progress on divergent prefixes M_f, the uncapped negative-only L⁻, and length-capped variants. Preserve the distinction between a consequence of provability, a nonproof, and two-sided independence. The [Cycle 27 report](INTEGRATED_REPORT.md) states the hypotheses for each existing conclusion.

## Start on the first turn

1. Check the branch and working tree. From `atg/` run `shasum -a 256 -c SHA256SUMS.txt` before editing, then `python3 -B verify.py --lean` and compare with [the recorded transcript](experiments/verification.txt). Investigate discrepancies without overwriting prior results.
2. Read the [status](RESEARCH_STATUS.md), [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature review](LITERATURE_REVIEW.md) and [revised paper](Geometry_and_Independence.tex). Check the [original kit](baseline/Track_A/README.md) when resolving a v1 convention. Give every role the full paper, the [common contract and original assignment](baseline/Track_A/WORK_ORDERS.md), the [claim template](baseline/Track_A/CLAIM_TEMPLATE.md), and the task below.
3. Use actual independent agents up to the available limit. With three worker slots, start G, E and R, then schedule L, X, D, A and Z as slots free. Keep both investigations active. The PI conducts separate mathematical work throughout, sends complementary results to the appropriate reviewers, and reassigns stalled roles. Do not wait for every report before starting the next useful test.

## Assignments

| Role | First deliverable |
|---|---|
| G · geometry | Test an information-sharing invariant against threshold gates, parity, alternative representations and cheap conversions. Give a lower bound with explicit assumptions or a counterexample. |
| E · execution | Audit the TC28-PMM machine below. Count states and steps, construct the table encoding and trace projection, and check short inputs and the smallest long input. |
| R · recovery | Use [PI-24](proofs/rank.md) and [R22](results/R/cycle22.md) to seek a decoder that works on an actual selected challenge despite alternative satisfying assignments. Identify any surviving shallow-list assumption. |
| L · logic | Check the exact L⁺ quantifiers, tableau syntax, witnessing theorem and output bounds for VTC⁰. Separate uniform function extraction from the nonuniform circuit consequence. |
| X · adversarial review | Reconstruct the reduction independently. Challenge the clock, promise, uniformity and converse. Also audit the strongest new NoRef₂ proposal for hidden advice, exponent bounds or planted challenges. |
| D · separation | Start from [D22a](results/D/cycle22.md). Test whether one missed seed over a polynomial window can force actual recovery for unrestricted R. State any extra assumption separately. |
| A · cumulative cost | Attack the length restriction and persistence using [A22](results/A/cycle22.md) and [R26b](results/R/cycle26.md). Try one fixed standard polylog loss and test the bound under arbitrary reuse. |
| Z · theory transfer | Independently reconstruct the witnessing or model argument with counting. Check what is needed for M_f and L⁻, and look for a route avoiding a new general circuit lower bound. |
| PI · integration | Audit PI-25, PI-27 through PI-29 and X26d. Seek an implementation-independent bridge from sharing to recovery on long replies. Test whether computing product prefixes suffices to build traces on the proposed family, and limit any converse to its exact scope. |

## TC28-PMM · Unresolved proof obligation

Test the following implication. A short proof, a counterexample to the proposed construction or a precise missing lemma are all useful outcomes.

    VTC⁰ ⊢ L⁺   ⇒   PMM(W, floor((log₂ W)²)) has polynomial-size
                      constant-depth nonuniform threshold circuits.

Use [L22's exact L⁺](results/L/cycle22.md), with no bound on Y. On input k one-hot W-by-W permutation matrices, the decision problem asks whether the permutation obtained by applying them in order sends 1 to 1. If claiming the entire product, justify all output entries and their total size. Fix k = floor((log₂ W)²), with W growing. Require the promised conclusion for all sufficiently large widths, or explicitly handle padding.

* **Witnessing.** Check [Cook and Nguyen, §9.2.5, Corollary 9.25](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=241) against the existential pair and bounded-number matrix. Check the polarity of every trace test. The universal string tail of M_f and L⁻ needs a separate argument.
* **Candidate construction.** Try q = W², h = ⌈log₂ W⌉. Install a trie solving every satisfiable input through h bits. On longer words follow the k permutations from point 1 and then reject. Audit the short output paths, h+1 detection, endpoint visibility before rejection, legal padding, and the time available already at n = h+1. Every genuine failure should force a long execution. Show how a circuit could read its endpoint despite the extractor choosing the formula.
* **Uniformity and cost.** Account for the trie as size-dependent data. Check that no fixed advice depends on the supplied matrices. Bound the serialized input, extracted pair, tableau and every projection by polynomials in W. Separate logical encoding markers from physical lengths. Do not silently infer uniformity from a nonuniform layout.
* **Logical boundary.** Even a verified implication would still need a lower bound for this precise product problem to obtain a nonproof by contraposition. The [AC⁰ argument](results/X/cycle14.md) does not supply it. P ≠ NP gives the standard truth direction for L⁺. There is no permission to infer TC⁰ hardness from that premise. For PI-29, parity is a direct stress test because flipping any one input flips the output. Require a replacement for the AC⁰ sensitivity step.

## Cycle decisions and records

- **28 · Reconstruct.** Produce independent machine and logic audits, one falsifiable test per role, and a concrete attack on the unrestricted selector. Record the first failed implication in each route.
- **29 · Attack.** Exchange the strongest surviving arguments. Test them under adaptive choices, arbitrary exponents and counting. If the proposed reduction works, isolate what additional theorem would be required and try an alternative route. If it fails, preserve the smallest obstruction and redirect the affected roles.
- **30 · Review and decide.** Compare progress toward NoRef₂, the assumptions used, the reach beyond prior results and the unresolved costs. Record a reasoned decision to expand, maintain or pause the VTC⁰ work. A reduction to an unproved circuit separation alone does not warrant replacing the primary route. Continue autonomously where a new technique offers meaningful progress.

Save each role's work under `results/ROLE/cycleNN.md` and integrated proofs under `proofs/`. Require two independent reviews before promoting a provisional claim used in a main conclusion. Preserve failed routes and finite checks separately. Update the ledger, graph, status, reports, literature, open problems and verification records. Revise the paper and PDF as warranted by reviewed results. Preserve earlier releases and use a fresh archive name. Verify a clean extraction and leave the next restart prompt in the status file.
