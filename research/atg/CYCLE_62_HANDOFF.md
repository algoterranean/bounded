# ATG · Cycle 62 handoff

**Edition 12 · completed through Cycle 61 · 22 December 2026 · branch atg**

Start with [status](RESEARCH_STATUS.md), [integrated report](INTEGRATED_REPORT.md), [paper](Geometry_and_Independence.tex) §§94–117, [ledger](MASTER_CLAIMS.csv), [graph](DEPENDENCY_GRAPH.md), [open problems](OPEN_PROBLEMS.md), [counterexamples](COUNTEREXAMPLES.md), [literature](LITERATURE_REVIEW.md) and [log](RESEARCH_LOG.md). Each role uses the [common contract](baseline/Track_A/WORK_ORDERS.md), [template](baseline/Track_A/CLAIM_TEMPLATE.md), papers, reports and verification tools. Confirm the branch and inspect local changes. From atg run these checks before editing.

```sh
shasum -a 256 -c SHA256SUMS.txt
out=$(mktemp)
python3 -B verify.py --lean > "$out" && cmp "$out" experiments/verification.txt
```

Preserve all earlier proofs, reports, guides, archives and the first 474 ledger rows byte for byte. Add new claim IDs. Change package.py to a fresh archive name. Before delivery build and inspect the PDF, verify the new ledger and transcript and independently test a clean extraction.

## Keep the ascent uniform where it matters

[PI-78–81](proofs/ascent57.md) change the priority. For E=T₀+Eval with all true universal nonuniform shallow names, provability of the eventual circuit lower bound is equivalent to standard truth. A proof of its independence in E would imply that the lower bound is false. The proof uses nonuniform covering lists and advice flags. It cannot simply be transferred to uniform FP or PV₁. The actual quadratic good lengths are unknown.

**H62-UNIFORM.** For native W₂, a polynomial failure window exists iff there is an FP/poly refuter. A selector can choose a different formula and the program can output any verifying assignment. Use the original clock. Attack the cost of producing advice common to every m-bit input in [X59b](results/X/cycle59.md). Distinguish unary preprocessing, per-program search, random bits and adaptive NP queries. Alternatively rule out the polynomial window itself under P ≠ NP. A conditional uniform result must state every extra premise. A useful negative test is whether a proposed argument can distinguish full true nonuniform E from the uniform true arithmetic with the corresponding execution grant in [PI-30](proofs/trace-totality.md).

## Test the execution and length limits separately

[PI-82–84](proofs/collection61.md) allow all admissible lengths in [a,N] at a common gate budget m=floor(a^k), even with Eval through s≥N gates and a missing m-row decision list, when m/s dominates every fixed polylogarithm. At k=2 the construction reaches every fixed separation exponent below two simultaneously. It does not reach two. [D60](results/D/cycle60.md) and [A61](results/A/cycle61.md) pay explicit terms for unequal lengths. [L61](results/L/cycle61.md) distinguishes the shorter omission from the simultaneous enlarged grants.

**H62-GAP.** First seek N≥a² at quadratic gates, then arbitrary fixed separation powers and finite chains. Separately seek a missing a²-row list with all evaluations through a fixed positive fraction of a² gates. [X61b](results/X/cycle61.md) explains why a layout revealing all keys via a linear-size extraction circuit fails in the latter problem. Look for a genuinely different use of storage or a proof of impossibility for general devices. [G57](results/G/cycle57.md) and [X57](results/X/cycle57.md) handle increasing access to earlier wires. Their hypotheses do not include future branch witnesses.

## Roles

Use the maximum available slots in waves. With four total begin G, E and R alongside the PI and fill openings with L, X, D, A and Z. Assign independent hostile reviews of any central result.

| Role | First test |
|---|---|
| G | Replace full-key extraction or improve the support estimates below the three-quarter exponent in PI-83. |
| E | Test the square and fixed-fraction execution separately. Attack native H40-SQUARE without an incidence restriction. |
| R | Challenge full joint dependence and overflow in R57 on actual selected labels. |
| L | Determine the least true or advice axioms needed for PI-78. Audit the ordered and arbitrary-error distinction in L57. |
| X | Try reconstructing keys by bounded slices. Check chronology, first edits, parameter sizes and all oracle calls. |
| D | Seek a uniform construction or obstruction for the two covering alternatives. Respect the distinction between short failures and FP. |
| A | Study shared work in generation of a common advice string, including the full verified witness cost. |
| Z | Compare uniform execution grants, VTC⁰ through VNL and the stated PV₁ interpretation. Check unbounded witness transfer in PI-80. |

The PI should attack both gaps and exchange relevant lemmas as they emerge. Keep P ≠ NP ⇒ NoRef₂ ultimate. Retain H50-QUAD over T₀, uncapped L⁻ and the original single challenge over V⁰(2). No progress here establishes PA or ZFC independence. Continue multiple cycles while progress warrants, preserving failed approaches and review status.
