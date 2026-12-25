# G1025 sparse normalized PLS point core

SparsePLSPoint.lean: 16 actual checked theorem declarations, official Lean4.26/Mathlib. Every axiom print standard foundations only. Actual Bool-as-F2 XOR and AND operations, homogeneous degree-two gate row evaluator, genuine supplied finite gate list and local bit histories.

- sq_eq, addF_zero_iff, chart_guard, same_anchor: exact F2 square/zero relation, free variable chart guard, copy anchor equality.
- row_iff, rows_iff_compute, compute_length: actual homogeneous finite gate constraints iff actual ordinary evaluation for all supplied words, deterministic gate history (ordinary words use actual default read, literal input legality is checked separately).
- read_zero, gate_zero, compute_zero, nonzero_chart: zero chart forces every input and every actual gate variable zero, contradicting a nonzero point; no need to add guards to all intermediate variables. Equal copied anchors separately forced by same_anchor.
- normalized_fixed_iff, normalized_improves, finite_fixed_exists: arbitrary finite neighbor/cost maps normalized by actual strict comparison, fixed point iff no improvement, genuine finite minimum theorem.
- projective_iff: exact chart+homogeneous gate+fixed-output existence iff actual computed output equals input.
- normalized_point_exists: genuine finite minimum yields actual nonzero chart point under explicit ordinary hypothesis that literal gate program computes the normalized map. This hypothesis is not secretly claimed verified: the circuit comparator/fanout/anchor compiler, max-occurrence and all-field-coordinate certificate equivalence are actual prose proof and finite tests, not this Lean theorem.

The model lower bound, external standard PLS completeness and exact old-language equivalence/upper T2^1, conditional P endpoint independence are paper-level results, not fully mechanized. Finite tests verify actual constructed homogeneous equations and boundary cases; no test is an unbounded proof. 
