# G1022 actual unweighted anchor proof

UnweightedAnchor.lean, pinned Lean 4.26.0/Mathlib, eight theorem declarations and eight axiom reports; all standard foundations only. Pure integer finite sums, exact partition into sides of 4m+1 vertices with 3m+1 pure and m ports. No assumed uniformly aligned state, no assumed optimization oracle.

- sum_repr: actual finite sum of signed entries equals cardinality minus twice some integer.
- signed_sum_bounds: actual sign sum magnitude ≤ number of entries, direct finite-set induction.
- total_odd_nonzero: actual total of 3m+1 pure and m port spins is nonzero.
- pure_plus_margin, pure_minus_margin: a coherent pure majority forces total side spin magnitude ≥2m+1, regardless of minority port signs.
- forced_minus, forced_plus: exact local stability sign implications for nonzero field.
- coherent_anchor: for genuine complete bipartite anchor's actual local flip inequalities and port perturbation bounds ±m, every stable configuration is uniformly coherent on each side and the two sides opposite, from the pure majority argument. No global coherent assumption.

The unweighted graph construction, actual regular edge list and DAG propagation, certificate-independent selector lower bound, named hull/omission and the P endpoint totality are audited ordinary paper proofs (G1022), not all formalized here. Previous G1019 Lean RankOneStability gives actual factor/nonfactor equivalence, ordinary max and local field identity. The new theorem specifically removes the root synchronization gap of naive clone blowup.
