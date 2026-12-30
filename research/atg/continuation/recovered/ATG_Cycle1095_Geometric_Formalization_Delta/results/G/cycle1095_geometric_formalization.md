# Cycle 1095 — actual kernel-checked geometric search checkpoints

## Highlights

* Official Lean 4.26.0 restored from upstream, SHA256 verified against the pinned installer; Mathlib official v4.26.0 revision 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67 restored with smoke test.
* Eight new source modules, 112 explicitly named definitions/structures/theorems, including 76 explicitly declared theorems. Fresh 123-module chart/MCVP DAG rebuild passed; combined 130-module audited DAG passed.
* All 6,668 C1093 manifest members and all six C1094 delta members preserved byte-for-byte. C1094 deterministic controls reproduced.

## G1095A — literal geometric existence, exact packed proof

The verified chain is GeoSISPack1095 → GeoSISStandardTotal1095 and GeoSISLift1095 → GeoSISBridge1095 → GeoSISWord1095.

* **GeoSISPack1095:** pack_inj_fixed, collision_range, collision_map_readback, exact_collision_instance, twice_domain, rank_payload_bound. Exact uniform dense list legality, actual binary digits from an input integer, zero-padding, actual modular dot products, exact radix packing and collision readback. Domain size exactly 2a, output below a.
* **GeoSISLift1095:** literal_rank_iff_collision, lift, project. Full nine-condition LitPoint including chart, canonical residues, symmetry, normalized rank-one identity, square/cube equations, row equation, nonzero certificate and ternary condition. Works even over composite moduli q≥3. Weighted modular sums use Nat arithmetic; the forward lift is explicit, including a differing coordinate witness, and inverse projection reads the finite ternary coordinates. Axiom audit: lift/project/equivalence only propext and Quot.sound.
* **GeoSISStandardTotal1095:** finite cardinality proves the exact packed collision exists, then produces distinct legal Boolean lists with matching row outputs. This is ordinary standard mathematics using Mathlib cardinality, not a first-order proof inside PV₁.
* **GeoSISBridge1095:** proves the actual weighted finite-list representation matches the lift's prefix semantics; dense_collision_rank links exact packed collision to the literal rank witness. dense_rank_total obtains standard totality unconditionally.
* **GeoSISWord1095:** exact row-major flattening, fixed-radix encoding and decoding, literal predicate preserved under bounded-entry equality (point_congr). dense_collision_word takes the actual supplied collision of packed integers and yields an actual numeric rank certificate w < 2^((3m+1)^2 ℓ), with decoded predicate satisfied. dense_rank_word_total closes standard unconditional existence, and dense_rank_polynomial_word checks a polynomial bound on the bit length, ≤16(nmℓ)^2. Checked with standard foundations only. Numeric word containing fixed-width row-major residues; leading zeroes recovered by length.

Independent mathematical audit confirmed Jeřábek 2007 theorem 2.3 yields randomized polynomial-time witnesses for Σ₁ᵇ totality provable in S₂¹+sWPHP(PV); theorem 3.1(ii) relates factor-two iWPHP instances over PV₁. Prior cryptographic separations of these WPHP variants already exist. On suitable growing-prime dimensions, literal ternary vector extraction solves SIS with norm ≤√m. Conditional nonproof of the exact first-order totality sentence follows from the corresponding SIS assumption **once the verifier/encoding interpretation is established**; no proof deriving SIS hardness, and no independence theorem mechanically checked. The supplied positive collision-to-word implication plus standard totality are checked, but the actual PV₁ object-language derivation (particularly feasible bit arithmetic and checker) is not. The pure-prime specialization still needs checked proof using no-zero-divisors rather than literal ternary constraint.

## G1095B — actual V⁰ semantic geometric gate-valuation reversal

**PaperIVBalancedChartEval1095** checked in arbitrary models satisfying V⁰ using the repository's actual marked strings, gate row descriptors and normalized sparse rank formula.

- marked_chart_selector: actual bounded comprehension creates correctly marked selector with unique chart wire zero.
- chart_original_eq: for identical source successor/cost gate descriptors, e=0, cost width=1 and selector X choosing the chart, an original local-optimum certificate exists iff the original gate-witness valuation exists. No acyclicity or functionality presumed; the three supplied valuations may coincide.
- chart_gate_rank: for any legal GateWF descriptor, construct a genuine sparse input in the model and prove its rank-witness existence equivalent to the original GateWitness. This leverages the checked original compiler, not an abstract substitution of proof relations.

This is an arbitrary-model intermediate characterization; not yet MCVP equivalence itself. The actual axiom TV0ActualMCVP.MCVPView uses layered arbitrary fan-in. A binary-gate embedding is insufficient.

**PaperIVChartFold1095** (five theorems) and **PaperIVChartAddresses1095** (four) check ordinary Nat/Bool three-row OR realization, neutral-edge masked AND/OR, exact finite prefix fold semantics, predecessor ordering, disjoint block addresses and polynomial row bounds. Standard arithmetic only; no implicit use of standard induction in nonstandard models.

Literal layered compiler design:
- chart wire 0, zero wire 1 driven by chart XOR chart
- each x<g initial row 1+x drives wire 2+x by chart AND chart iff I(x), otherwise XOR chart chart
- block start L(z,x)=1+g+(zg+x)(1+3g), for z<d,x<g. Row L initializes accumulator to 1 for AND or 0 for OR according to G.
- for each u<g emit three rows L+1+3u through L+3+3u, consuming prior accumulator and V(z,u) if E(z,u,x), otherwise chart (AND neutral) or wire1 (OR neutral). OR uses XOR, AND, XOR; AND uses AND and two safe identity-by-chart AND rows.
- row k drives wire k+1, all inputs earlier. Final block result is V(z+1,x)=L+3g+1. Total rows=1+g+dg(1+3g), and r=m. V(0,x)=2+x.
- V⁰ proof must emit actual four marked selectors by bounded comprehension; use internal rectangle coverage and membership/uniqueness, then bounded induction on prospective predecessors to extract MCVPView. d=0 or g=0 handled vacuously for literal MCVPView. TV⁰ upper proof converse needs uniform layered evaluation (dual rails for XOR, hold old values, one gate per step) of actual acyclic typed descriptors, not merely standard finite evaluator.

## Next cycle

Prioritize actual pure-polynomial prime specialization and uniform decidable verifier/payload interface, then internal bounded-arithmetic iWPHP proof rather than more geometric variants. Independently extend arbitrary-model chart_gate_rank to the actual literal layered MCVP compiler and V⁰ recurrence projection. A strong unconditional PV₁ independence result is not claimed. No public repo changes.
