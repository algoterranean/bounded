# ATG · Cycle 40 handoff

**Completed through Cycle 39 · edition 8 · branch `atg`**

Start with [status](RESEARCH_STATUS.md) and the [edition 8 report](INTEGRATED_REPORT.md). Keep the hierarchy toward PV₁ primary. The computational objective is P ≠ NP ⇒ NoRef₂. The [Cycle 36 brief](CYCLE_36_HANDOFF.md) is historical. H36-PATH has a negative answer.

## Reproduce before editing

Check the branch and working tree. From the folder containing this guide run

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Inspect the [paper](Geometry_and_Independence.tex), especially §§33–38 and 50–68, [claims](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [log](RESEARCH_LOG.md) and [sources](LITERATURE_REVIEW.md). Every role gets the whole paper, [contract and work orders](baseline/Track_A/WORK_ORDERS.md), [claim template](baseline/Track_A/CLAIM_TEMPLATE.md), executable controls and relevant reports. Preserve the original kit, earlier archives and the first 269 ledger entries. Add decisions with new IDs. Use a copy for PDF rebuilds before verifying a delivery manifest.

## The first target

**H40-SQUARE is open.** For some fixed rational c>0, can we show that bare V⁰ does not prove

    ∃a ∀E [m(E)>a → ∃Y (Good(Y) ∧ n(Y)≤c m(E)² ∧ ∀Z ¬Succ(E,Y,Z))] ?

Clear the denominator. Retain [L22](results/L/cycle22.md), v1 unary indices, invalid defaults, any verifying output and the full inclusive (n+2)² time. The [positive hull](proofs/negative-caps.md) already supplies a model of this sentence. The missing model requires a single table at a time with successful traces on all internally supplied pairs through the cap, for cofinally many sizes. First seek any fixed logarithmic loss if the full square resists. Explain how the chosen method handles arbitrary fixed term depth and polynomial exponents. Try to exploit uniformity in V⁰, since demanding an argument for T₀ can add a genuine burden.

[L39c](results/L/cycle39.md) proves that for the indicated cut-closed theories separate nonproofs at arbitrarily high fixed powers would suffice for uncapped L⁻. One quadratic bound, even if achieved, would leave the higher powers. The [D28b](results/D/cycle28.md) consequence concerns the nonuniform theory. The central selector problem requires a separate argument.

## Keep these conclusions distinct

* [PI-45](proofs/common-failures.md) provides a model with one common challenge against **all** programs of length ≤m at a large quadratic coefficient. [E39a](results/E/cycle39.md) gives a bare V⁰ per-pair solver at a small coefficient. Its table depends on the supplied assignment. Neither solves H40-SQUARE.
* [L39a](results/L/cycle39.md) concerns an explicitly coded list. In a generated hull a string listing all programs need not exist. The list statement is false in the standard model. Use this as a warning about the interpretation of an independence result.
* [PI-46](proofs/common-failures.md) and [PI-47](proofs/negative-caps.md) are unconditional formal independence results. They do not decide standard truth. Although the latter has no positive trace, its negative quantifier can still miss actual executions. Providing full trace existence remains a separate diagnostic.
* [PI-43](proofs/comparison.md) refutes the converse at the near-square cutoff. The zero-cutoff [PI-41](proofs/paths.md) theorem stands. [X36](results/X/cycle36.md) has an analogue of the positive construction with parity. No corresponding parity installation or sensitivity estimate has been verified.
* [Z36](results/Z/cycle36.md) uses nonuniform function expansions. Separate its trace criterion from [Z32a](results/Z/cycle32.md) for the named PV₁ translation. Do not infer independence upward.

## Assignments

Launch G, E and R first with three available workers, then L, X, D, A and Z as slots free. The PI studies the main dialogue throughout. Use approximately 50% hierarchy, 30% geometry and 20% direct selection across the cycles.

| Role | Concrete test |
|---|---|
| G | Can code distance and a modular or algebraic substitute for sensitivity support a common quadratic challenge over parity? First defeat local pair switching explicitly. |
| E | Turn [E39a](results/E/cycle39.md) into simultaneous installation on a finite dialogue. Charge implicit addressing, header width, rewinds, preprocessing and every row through T. |
| R | Test dense constructive recovery beyond [R36](results/R/cycle36.md) without the external oracle. Seek labels or a verified hit on actual selections using [R38](results/R/cycle38.md). |
| L | Reconstruct the cut and padding arguments in bare V⁰. Attack H40-SQUARE via the uniform [success-only criterion](results/L/cycle28.md). |
| X | Independently stress the order of fixing random data in PI-42–47 and any new lower bound. Check whether a standard successful run must occur inside the claimed hull. |
| D | Seek a uniform separation consequence that helps on long selected formulas. Review [D39a,b](results/D/cycle39.md) independently. Avoid silently changing the width or advice. |
| A | Try to store and revise many dependent answers using the [interval method](results/A/cycle39.md) or give a concrete high-reuse obstruction. Count cumulative costs. |
| Z | Test positive proofs after total executions at VTC⁰, VNC¹, VL, VNL and TV⁰/VPV through PV₁. Specify each theory and verifier. Is there an effective variant of Z36b with weaker truth axioms? |

In Cycle 41 exchange the best constructions and seek a complete interaction or explicit counterexample. In 42 reassess both polarities, the first missing computation and surviving invariants at each stage. Continue on genuinely distinct leads. Require independent hostile review of central claims. Record failures, corrections, sources, proofs and finite controls. Update the paper, transcript and guides, use a fresh name in [package.py](package.py), and test the release in a clean extraction against the manifest, earlier records and PDF text.

## Restart prompt

> Resume ATG at Cycle 40 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md` and `atg/CYCLE_40_HANDOFF.md`, verify edition 8, and run all eight roles at maximum concurrency in waves. Keep the ascent toward PV₁ primary and P ≠ NP ⇒ NoRef₂ ultimate. Attack H40-SQUARE for individual programs in bare V⁰, audit PI-42–47, pursue unbounded powers through L39c, and test the original single-challenge problem over V⁰(2). Run Cycles 40–42 autonomously and continue while progress warrants. Review the central deductions independently, preserve prior releases, update the research records and verify a fresh continuation package.
