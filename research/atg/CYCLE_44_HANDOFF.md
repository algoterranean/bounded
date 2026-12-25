# ATG · Cycle 44 handoff

**Edition 9 · completed through Cycle 43 · branch atg**

Read [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) especially §§59–77, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [questions](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [sources](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). All roles get these, the [contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), proofs, reports and tools. The [Cycle 40 brief](CYCLE_40_HANDOFF.md) retains H40-SQUARE.

Before editing check Git and run from atg

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Retain the first 307 ledger rows byte for byte, all earlier proofs, role reports, baseline and release archives. Use new claim IDs, new filenames and a fresh archive name in package.py. Build and verify a clean extraction separately.

## H44-TOTAL

Use the [three sentences](proofs/circuits40.md). At size n² as a first test, construct a model of V⁰ or T₀ with cofinally many admissible n and one circuit per such n having a represented evaluation on **every** n-bit word and accepting exactly the internally satisfiable ones. A proof of T instead would also settle this test. PI-49 gives the other model. [X40b](results/X/cycle40.md) gives totality at one nonstandard n, enough against every fixed standard threshold. [PI-48](proofs/circuits40.md) gives cofinal accepting witnesses with no guarantee on rejects. Neither gives the required combination. The totality grant here is local to designated circuits. Giving all circuits total evaluations is a separate and stronger diagnostic.

Try eliminating the largest scale by treating smaller solvers as oracles. In a fixed finite fragment protect the inputs to earlier calls with successive fresh restrictions and only then reveal their answers. At fixed smaller data, star support can be found without exposing the remaining independent stars. The real obstacle is choosing smaller data depending on the larger random tapes. Read the [failed joint strategies](COUNTEREXAMPLES.md) first. Another approach is to obtain actual independence in a weaker family with local totality on a quantified interval. Specify the threshold quantifier and aim for an interval that grows by an unbounded polynomial exponent.

## Allocation

Use three workers alongside the PI when four slots are available. Rotate G, E, R, then L, X, D, A and Z as slots open. In the second cycle exchange concrete lemmas, then review each integrated argument in the third.

| Role | Test |
|---|---|
| G | Replace the single Fourier support of G40b or give an obstruction for the actual adaptive indicator. Audit G43's list quantifier. |
| E | Verify X42's intermediate gates and seek a fixed coefficient bound. Examine how much of the compressed decoder runs natively without any input preprocessing. |
| R | Remove the need to report the constraints in R41b, or obtain one hit on an unrestricted selected challenge. |
| L | Verify the two-child argument L40a and test cofinality versus a fixed threshold for total evaluation. |
| X | Attack the adaptive conditioning problem in H44-TOTAL and the finite-fragment estimates. Check the exact formalizations against Pich. |
| D | Use D40c to force a selection or local prediction without assuming the seed was selected. |
| A | Price simultaneous records for adaptive replies and distinguish supplied lists E40 from an online dialogue. |
| Z | Audit Z40's nonuniform closure. Investigate what survives for V⁰(2), VTC⁰, VNC¹, VL, VNL, TV⁰ and the named PV₁ translation. |
| PI | Integrate the totality test while attacking the individual native H40-SQUARE at a fixed coefficient or fixed polylog loss. |

No ordinary SAT circuit lower bound has been established. No existential threshold can be replaced by a standard numeral without proof. Full executions alone do not give internal circuits of arbitrary size. Treat P ≠ NP, NP ⊄ P/poly, and hardness at almost every length separately.

## Restart

> Resume ATG at Cycle 44 on branch `atg` under the original PI mandate. Read `atg/RESEARCH_STATUS.md`, `atg/CYCLE_44_HANDOFF.md`, the paper and supporting records. Verify edition 9 before editing. Run all eight roles at maximum concurrency in waves. Keep the ascent toward PV₁ primary and P ≠ NP ⇒ NoRef₂ ultimate. Audit PI-48–52, attack H44-TOTAL at cofinal lengths, and continue H40-SQUARE for individual native programs. Run Cycles 44–46 autonomously and continue while progress warrants. Preserve previous releases, review central claims independently and verify a fresh continuation package.
