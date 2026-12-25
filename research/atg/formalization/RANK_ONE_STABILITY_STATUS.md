# G1019 Lean field/integer core

RankOneStability.lean, pinned Lean4.26/Mathlib v4.26. Actual finite integer sign matrices and actual finite sums. 19 theorem declarations with all 19 printed dependencies standard foundations only. Ordinary standard mathematical statements, not a full bounded arithmetic theorem.

- signed_sq, outer_rankone, recover: factor/coordinate equivalence with actual pivot minors, symmetry, diagonal one through exact integer sign multiplication.
- flip_signed, flip_at, flip_of_ne: true coordinate sign flip and preservation of signedness.
- energy_decompose, incident_eq, flip_delta: true finite ordered double energy sum decomposes into unchanged off-site and incident rows, with actual zero diagonal and symmetry, giving change -4 times incident sum (double-counted ordered energy; ordinary unordered E has -2).
- local_iff_flip, coordinate_stable_iff: rank-one linear inequalities precisely local flip optimality, both presentations.
- bits_signed, signed_bits_image, standard_total: actual finite sign/Boolean domain and ordinary finite maximum yields genuine standard stable rank-one witness. No assumed existence of a global maximum: uses Mathlib finite-set maximum theorem.
- positive_margin, negative_margin, threshold_forced: precise integer dominance gate lemma from actual incoming H and outgoing R with |R|<Q; every stable sign is forced (not only one trajectory).
- and_relative_truth, or_relative_truth: verified all 8 signed cases for each gate's relative anchor input, no axioms.

Not yet checked: whole bounded-fanout reference-copy DAG assembly and exact global uniqueness, AC0 input map/modular lower/canonical hull, unary polynomial-time bounded arithmetic proof, external PLS completeness and endpoint theory consequence. Those are independently reviewed prose (G1019). Actual standard_total is a classical finite proof; does not by itself establish any old-language theory proves the sentence.
